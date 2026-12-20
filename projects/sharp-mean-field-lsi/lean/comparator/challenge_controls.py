#!/usr/bin/env python3
"""Prepare genuine Comparator rejection controls without changing the package.

This command only writes temporary Lean sources and checker configurations. It
does not run Lean or Comparator, and it does not certify any result. Compile and
export the generated modules in separate environments, then use the genuine
Comparator with the corresponding configuration and exports.

By default the rejection controls select the first target to avoid exporting the
other mathematical interfaces unnecessarily. The positive package configuration
must continue to select all targets. Use --all-targets to retain all targets in
the rejection controls as well.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re


PACKAGE = Path(__file__).resolve().parent
PROJECT = Path(__file__).resolve().parents[2]
NAMESPACE = "SharpMeanFieldLSIChallenge"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
FORBIDDEN = NAMESPACE + ".comparatorControlForbidden"
MISSING = "LSIComparatorControl.missing"
MARKER = "/-! ## Proof targets -/"


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def prepare(challenge: Path, manifest: Path, output: Path, all_targets: bool) -> dict:
    source = challenge.read_text()
    data = json.loads(manifest.read_text())
    targets = data["targets"]
    names = [target["name"] for target in targets]
    if not names or len(set(names)) != len(names):
        raise ValueError("The manifest must have distinct, nonempty theorem targets")
    if data["target_count"] != len(names):
        raise ValueError("The manifest target count does not match its inventory")
    if data["comparator"].get("definition_names") != []:
        raise ValueError("Definition holes are forbidden in this package")
    if re.findall(r"^import (.+)$", source, re.MULTILINE) != ["Mathlib"]:
        raise ValueError("Challenge must import only Mathlib")
    if source.count(MARKER) != 1:
        raise ValueError("Expected exactly one proof-target section")
    prefix, proof_section = source.split(MARKER)
    if "sorry" in re.sub(r"/\-.*?\-/|--[^\n]*", "", prefix, flags=re.DOTALL):
        raise ValueError("Unexpected admission before the target section")
    pattern = re.compile(
        r"^theorem (?P<name>[A-Za-z0-9_]+) : "
        r"(?P<statement>[A-Za-z0-9_]+) := by\n  sorry\b",
        re.MULTILINE,
    )
    matches = list(pattern.finditer(proof_section))
    found = [NAMESPACE + "." + match["name"] for match in matches]
    if found != names:
        raise ValueError("Challenge proof targets do not exactly match the manifest")
    for match, target in zip(matches, targets):
        if NAMESPACE + "." + match["statement"] != target["statement"]:
            raise ValueError("A target theorem uses an unexpected statement")

    first = matches[0]
    wrong_proofs = (
        proof_section[: first.start()]
        + "theorem " + first["name"] + " : True := by\n  trivial"
        + proof_section[first.end() :]
    )
    wrong = prefix + MARKER + wrong_proofs
    forbidden_proofs = pattern.sub(
        lambda match: (
            "theorem " + match["name"] + " : " + match["statement"]
            + " := by\n  exact False.elim comparatorControlForbidden"
        ),
        proof_section,
    )
    forbidden = (
        prefix + MARKER + "\n\naxiom comparatorControlForbidden : False\n"
        + forbidden_proofs
    )
    if re.search(r"\bsorry\b", forbidden_proofs):
        raise ValueError("An admission remains in the forbidden-axiom control")

    selected = names if all_targets else names[:1]
    base = {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": selected,
        "definition_names": [],
        "permitted_axioms": AXIOMS,
    }
    configurations = {
        "reject-changed-statement.json": dict(base, challenge_module="ControlWrongStatement"),
        "reject-forbidden-axiom.json": dict(base, solution_module="ControlForbiddenAxiom"),
        "reject-missing-target.json": dict(base, theorem_names=selected + [MISSING]),
    }
    sources = {
        "ControlWrongStatement.lean": wrong,
        "ControlForbiddenAxiom.lean": forbidden,
    }
    record = {
        "status": "prepared_not_executed",
        "challenge_sha256": sha256(source),
        "manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest(),
        "positive_target_count": len(names),
        "control_targets": selected,
        "definition_names": [],
        "sources": {name: {"sha256": sha256(text)} for name, text in sources.items()},
        "checks": [
            {
                "configuration": "reject-changed-statement.json",
                "challenge_export_module": "ControlWrongStatement",
                "solution_export_module": "Solution",
                "expected_exit_code": 1,
                "expected_log_fragments": ["theorem statement do not match", names[0]],
            },
            {
                "configuration": "reject-forbidden-axiom.json",
                "challenge_export_module": "Challenge",
                "solution_export_module": "ControlForbiddenAxiom",
                "expected_exit_code": 1,
                "expected_log_fragments": ["Illegal axiom", FORBIDDEN],
            },
            {
                "configuration": "reject-missing-target.json",
                "challenge_export_module": "Challenge",
                "solution_export_module": "Solution",
                "expected_exit_code": 1,
                "expected_log_fragments": ["Const not found", MISSING],
            },
        ],
        "instructions": [
            "Compile Challenge and Solution in separate Lean environments.",
            "Compile the two control modules against the same pinned Mathlib.",
            "Export the selected theorem names and the three permitted axioms.",
            "Include LSIComparatorControl.missing in the missing-target Comparator configuration only, not the exporter target list.",
            "Run the genuine Comparator with each generated configuration and the corresponding --challenge-from-export and --solution-from-export paths.",
            "Check both exit code and diagnostic, and preserve the actual logs.",
            "The positive run must use the package configuration with every target, not a rejection-control configuration.",
        ],
    }
    output.mkdir(parents=True, exist_ok=False)
    for name, text in sources.items():
        (output / name).write_text(text)
    for name, config in configurations.items():
        (output / name).write_text(json.dumps(config, indent=2) + "\n")
    (output / "controls.json").write_text(json.dumps(record, indent=2) + "\n")
    return record


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="New temporary output directory")
    parser.add_argument("--challenge", type=Path, default=PACKAGE / "Challenge.lean")
    parser.add_argument("--manifest", type=Path, default=PACKAGE / "challenge-targets.json")
    parser.add_argument("--all-targets", action="store_true", help="Select all targets for rejection controls")
    args = parser.parse_args()
    record = prepare(args.challenge, args.manifest, args.output, args.all_targets)
    print(json.dumps({
        "status": record["status"],
        "output": str(args.output.resolve()),
        "positive_target_count": record["positive_target_count"],
        "control_target_count": len(record["control_targets"]),
    }))


if __name__ == "__main__":
    main()
