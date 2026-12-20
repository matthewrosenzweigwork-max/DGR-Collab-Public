#!/usr/bin/env python3
"""Run the official Linux Comparator on the independent challenge and solution.

This command requires the pinned Lean compiler, clean pinned dependencies, their
Mathlib cache, bubblewrap, and trusted independent kernels. A separately named
checker toolchain can check exports, while the compiler and exporter remain
pinned. Both prefixes and their executable hashes are recorded. No unsandboxed
fallback is provided. The output directory must be new. Failed commands and
their actual exits remain in its receipt and logs.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys

from challenge_controls import prepare


AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
PRIMITIVES = [
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Nat.add", "Nat.sub",
    "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq",
    "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
    "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce",
    "Nat", "String", "String.mk", "Char", "optParam", "autoParam",
    "semiOutParam", "outParam",
]
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.35.0-rc3"
EXPECTED_MATHLIB = "ec6a61cec0d8f9fda04453e9bb5761a79aa43a70"


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for part in iter(lambda: f.read(1024 * 1024), b""):
            h.update(part)
    return h.hexdigest()


def utc() -> str:
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--project", type=Path, required=True, help="Native lean/comparator/ directory")
    ap.add_argument("--toolchain", type=Path, required=True, help="Pinned release directory")
    ap.add_argument("--checker-toolchain", type=Path,
                    help="Optional separately recorded trusted Comparator/kernel release")
    ap.add_argument("--output", type=Path, required=True, help="New evidence directory")
    ap.add_argument("--manifest", type=Path, required=True, help="challenge-targets.json")
    ap.add_argument("--reuse-solution-receipt", type=Path,
                    help="Reuse the verified Solution export from a trusted prior run of this package")
    args = ap.parse_args()
    project = args.project.resolve()
    source_root = project.parent
    tc = args.toolchain.resolve() / "bin"
    checker_tc = (args.checker_toolchain or args.toolchain).resolve() / "bin"
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    logs = out / "logs"
    logs.mkdir()
    receipt = {
        "status": "running",
        "started_utc": utc(),
        "scope": "All manifest challenge targets compared to existing proofs; separate negative controls. Cached pinned dependency artifacts reused.",
        "project": str(project),
        "toolchain": str(tc.parent),
        "checker_toolchain": str(checker_tc.parent),
        "checker_toolchain_matches_compiler": checker_tc == tc,
        "commands": [],
    }

    def save() -> None:
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def run(name: str, argv: list, *, cwd: Path = project, expected: int = 0,
            export: Path | None = None, env_overrides: dict | None = None) -> str:
        argv = [str(x) for x in argv]
        record = {"name": name, "argv": argv, "cwd": str(cwd),
                  "started_utc": utc(), "expected_exit_code": expected}
        if env_overrides:
            record["environment_overrides"] = env_overrides
        env = dict(os.environ, **(env_overrides or {}))
        receipt["commands"].append(record)
        save()
        print("Running " + name, flush=True)
        with (logs / (name + ".log")).open("wb") as log:
            if export is None:
                result = subprocess.run(argv, cwd=cwd, stdout=log, stderr=subprocess.STDOUT, env=env)
            else:
                with export.open("wb") as data:
                    result = subprocess.run(argv, cwd=cwd, stdout=data, stderr=log, env=env)
        record.update(exit_code=result.returncode, completed_utc=utc())
        if export is not None:
            record.update(export=str(export), export_sha256=sha(export))
        save()
        text = (logs / (name + ".log")).read_text(errors="replace")
        if result.returncode != expected:
            print(text[-12000:], file=sys.stderr)
            raise RuntimeError(f"{name}: expected exit {expected}, got {result.returncode}")
        return text

    def box(argv: list, writable: list[Path] | None = None, cwd: Path = project) -> list:
        command = ["bwrap", "--die-with-parent", "--unshare-net", "--ro-bind", "/", "/",
                   "--dev", "/dev", "--proc", "/proc"]
        for path in writable or []:
            command += ["--bind", str(path), str(path)]
        return command + ["--chdir", str(cwd), "--"] + [str(x) for x in argv]

    try:
        assert platform.system() == "Linux", "Official sandboxed replay requires Linux"
        assert os.getuid() != 0, "Run the verifier as an unprivileged user"
        assert shutil.which("bwrap"), "bubblewrap is required"
        assert (project / "lean-toolchain").read_text().strip() == EXPECTED_TOOLCHAIN
        config = json.loads((project / "comparator.json").read_text())
        manifest = json.loads(args.manifest.read_text())
        targets = [row["name"] for row in manifest["targets"]]
        assert len(targets) == manifest["target_count"]
        assert config["challenge_module"] == "Challenge"
        assert config["solution_module"] == "Solution"
        assert config["theorem_names"] == targets
        assert config["definition_names"] == []
        assert config["permitted_axioms"] == AXIOMS
        assert "external_kernels" not in config
        tool_names = ["lean", "lake", "leanexport"]
        for name in tool_names:
            assert os.access(tc / name, os.X_OK), "Missing pinned tool: " + name
        checker_names = ["lean", "lake", "leanchecker", "nanoda_bin"]
        if os.access(checker_tc / "con-ron", os.X_OK):
            checker_names.append("con-ron")
        for name in checker_names:
            assert os.access(checker_tc / name, os.X_OK), "Missing trusted checker tool: " + name
        receipt["tool_sha256"] = {name: sha(tc / name) for name in tool_names}
        receipt["checker_tool_sha256"] = {name: sha(checker_tc / name) for name in checker_names}
        os.environ["PATH"] = str(tc) + os.pathsep + os.environ.get("PATH", "")
        os.environ["LEAN_NUM_THREADS"] = "2"
        os.environ["LEAN_ABORT_ON_PANIC"] = "1"
        allowed_cpus = sorted(os.sched_getaffinity(0))
        os.sched_setaffinity(0, allowed_cpus[:2])
        receipt["cpu_affinity"] = sorted(os.sched_getaffinity(0))
        version = run("version", [tc / "lean", "--version"])
        assert "version 4.35.0-rc3," in version
        checker_env = {"PATH": str(checker_tc) + os.pathsep + os.environ["PATH"],
                       "LEAN_SYSROOT": str(checker_tc.parent)}
        run("checker-version", [checker_tc / "lean", "--version"], env_overrides=checker_env)
        lock = json.loads((project / "lake-manifest.json").read_text())
        dependencies = []
        for dep in lock["packages"]:
            path = project / ".lake/packages" / dep["name"]
            actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
            assert actual == dep["rev"], "Dependency revision mismatch: " + dep["name"]
            subprocess.run(["git", "-C", str(path), "diff", "--quiet", "HEAD", "--"], check=True)
            dependencies.append({"name": dep["name"], "revision": actual})
        assert next(row["revision"] for row in dependencies if row["name"] == "mathlib") == EXPECTED_MATHLIB
        receipt["dependencies"] = dependencies
        receipt["target_count"] = len(targets)
        receipt["theorem_names"] = targets
        source_paths = [p for p in source_root.rglob("*.lean") if ".lake" not in p.parts]
        protected = source_paths + [base / name for base in [source_root, project] for name in
                                    ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]]
        protected += [p for p in project.iterdir() if p.is_file() and p.suffix in {".py", ".json", ".md"}]
        protected = list(dict.fromkeys(protected))
        before = {str(p.relative_to(source_root)): sha(p) for p in protected}
        receipt["source_sha256_before"] = before
        receipt["manifest_sha256"] = sha(args.manifest)
        run("sandbox-preflight", ["bwrap", "--unshare-user", "--unshare-pid", "--unshare-net",
                                   "--ro-bind", "/", "/", "--proc", "/proc", "--dev", "/dev", "/usr/bin/true"])
        lake = [tc / "lake"]
        writable_cache_roots = [project / ".lake", (project / ".lake/packages").resolve()]
        run("build-challenge", box(lake + ["build", "Challenge"], writable_cache_roots))
        lean_path = run("lean-path", lake + ["env", "printenv", "LEAN_PATH"]).strip()
        resolved = [(Path(p) if Path(p).is_absolute() else project / p).resolve()
                    for p in lean_path.split(":") if p]
        allowed_roots = {(project / ".lake/build-challenge/lib/lean").resolve(),
                         (tc.parent / "lib/lean").resolve()}
        allowed_roots.update((project / ".lake/packages" / dep["name"] / ".lake/build/lib/lean").resolve()
                             for dep in lock["packages"])
        assert resolved and all(p in allowed_roots for p in resolved), "Unexpected LEAN_PATH entry"
        receipt["lean_path"] = list(map(str, resolved))
        control_objects = out / "control-objects"
        control_objects.mkdir()
        os.environ["LEAN_PATH"] = str(control_objects) + ":" + ":".join(map(str, resolved))
        controls = out / "controls"
        controls_record = prepare(project / "Challenge.lean", args.manifest, controls, False)
        exports = {}
        export_hashes = {}
        selected = controls_record["control_targets"]

        def export_module(module: str, names: list[str]) -> None:
            data = out / (module + ".ndjson")
            run("export-" + module, box([tc / "leanexport", module, "--", *names, *AXIOMS, *PRIMITIVES]), export=data)
            exports[module] = data
            export_hashes[module] = sha(data)
            data.chmod(0o444)

        # Freeze the independent reference before elaborating any solution code.
        challenge_object = project / ".lake/build-challenge/lib/lean/Challenge.olean"
        receipt["challenge_object_sha256"] = sha(challenge_object)
        export_module("Challenge", targets)
        if args.reuse_solution_receipt:
            # A prior comparison can fail on the reference even after a successful
            # Solution build and export. Bind that exact export to its proof sources.
            previous_path = args.reuse_solution_receipt.resolve()
            previous = json.loads(previous_path.read_text())
            for key in ("tool_sha256", "dependencies", "theorem_names", "project",
                        "toolchain", "lean_path"):
                assert previous[key] == receipt[key], "Previous run differs: " + key
            changed_reference = {"comparator/" + name for name in
                                 ("Challenge.lean", "make_challenge.py", "challenge-targets.json",
                                  "run_challenge_comparator.py")}
            def proof_inputs(files):
                return {key: value for key, value in files.items() if key not in changed_reference}
            assert proof_inputs(previous["source_sha256_before"]) == proof_inputs(before), \
                "Previous proof inputs differ"
            prior = {record["name"]: record for record in previous["commands"]}
            assert prior["build-solution"]["exit_code"] == prior["export-Solution"]["exit_code"] == 0
            frozen = previous_path.parent / "Solution.ndjson"
            assert str(frozen) == prior["export-Solution"]["export"]
            assert frozen.is_file() and not frozen.stat().st_mode & 0o222
            digest = sha(frozen)
            assert digest == prior["export-Solution"]["export_sha256"], "Previous export changed"
            receipt["reused_solution"] = {
                "receipt": str(previous_path), "receipt_sha256": sha(previous_path),
                "prior_comparison_status": previous["status"],
                "build": prior["build-solution"], "export": prior["export-Solution"],
                "export_sha256": digest, "unchanged_proof_input_count": len(proof_inputs(before)),
            }
            exports["Solution"] = frozen
            export_hashes["Solution"] = digest
            save()
        else:
            run("build-solution", box(lake + ["build", "Solution"], writable_cache_roots))
            export_module("Solution", targets)
        assert sha(challenge_object) == receipt["challenge_object_sha256"], "Challenge object changed during solution build"
        assert sha(exports["Challenge"]) == export_hashes["Challenge"], "Frozen challenge export changed"
        for module in ["ControlWrongStatement", "ControlForbiddenAxiom"]:
            if module.startswith("Control"):
                run("compile-" + module, box([tc / "lean", "-o", control_objects / (module + ".olean"),
                                              controls / (module + ".lean")], [control_objects], controls), cwd=controls)
            names = targets if module in {"Challenge", "Solution"} else selected
            export_module(module, names)
        kernels = {"nanoda": [str(checker_tc / "nanoda_bin")]}
        if "con-ron" in checker_names:
            kernels["con-ron"] = [str(checker_tc / "con-ron")]
        receipt["external_kernels"] = kernels

        def compare(name: str, cfg: dict, left: str, right: str, expected: int) -> str:
            cfg = dict(cfg, external_kernels=kernels)
            config_path = out / (name + ".json")
            config_path.write_text(json.dumps(cfg, indent=2) + "\n")
            return run(name, [checker_tc / "lake", "comparator", "--config", config_path,
                              "--challenge-from-export", exports[left],
                              "--solution-from-export", exports[right]], expected=expected, cwd=out,
                       env_overrides=checker_env)

        for control in controls_record["checks"]:
            control_config = json.loads((controls / control["configuration"]).read_text())
            log = compare(Path(control["configuration"]).stem, control_config,
                          control["challenge_export_module"], control["solution_export_module"],
                          control["expected_exit_code"])
            for fragment in control["expected_log_fragments"]:
                assert fragment in log, "Control did not give its expected diagnostic: " + fragment
        positive = compare("official-comparator", config, "Challenge", "Solution", 0)
        positive_fragments = ["nanoda kernel accepts the solution",
                              "Lean default kernel accepts the solution", "Your solution is okay!"]
        if "con-ron" in kernels:
            positive_fragments.append("con-ron kernel accepts the solution")
        for fragment in positive_fragments:
            assert fragment in positive, "Missing positive kernel diagnostic: " + fragment
        after = {str(p.relative_to(source_root)): sha(p) for p in protected}
        receipt["source_sha256_after"] = after
        assert before == after, "Sources changed during verification"
        assert sha(args.manifest) == receipt["manifest_sha256"], "Target manifest changed"
        assert all(sha(tc / name) == digest for name, digest in receipt["tool_sha256"].items()), "Verification tools changed"
        assert all(sha(checker_tc / name) == digest for name, digest in receipt["checker_tool_sha256"].items()), "Checker tools changed"
        assert all(sha(exports[name]) == digest for name, digest in export_hashes.items()), "Frozen export changed"
        for dep in lock["packages"]:
            path = project / ".lake/packages" / dep["name"]
            actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
            assert actual == dep["rev"], "Dependency revision changed: " + dep["name"]
            subprocess.run(["git", "-C", str(path), "diff", "--quiet", "HEAD", "--"], check=True)
        receipt["dependency_sources_unchanged"] = True
        receipt["export_sha256"] = export_hashes
        receipt["checking_inputs_sha256"] = {str(p.relative_to(out)): sha(p)
                                            for p in [*out.glob("*.json"), *controls.glob("*")]
                                            if p.is_file() and p.name != "receipt.json"}
        receipt["status"] = "pass"
        receipt["completed_utc"] = utc()
        save()
        print(f"PASS: {len(targets)} targets, official Comparator, Lean and {', '.join(kernels)}, three rejection controls.")
        return 0
    except Exception as exc:
        receipt.update(status="failed", completed_utc=utc(), error=str(exc))
        save()
        print(str(exc), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
