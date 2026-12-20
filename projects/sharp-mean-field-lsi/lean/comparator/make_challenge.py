#!/usr/bin/env python3
"""Package the frozen, concrete Lean definitions and selected paper result targets.

This generator reads existing sources and writes only the three challenge-package
files. It does not change mathematical definitions, theorem types, or proofs.
"""
from pathlib import Path
import hashlib
import json
import re

PACKAGE = Path(__file__).resolve().parent
PROJECT = Path(__file__).resolve().parents[2]
LEAN = PROJECT / 'lean'
NAMESPACE = 'SharpMeanFieldLSIChallenge'
R = 'SharpSymmetricLSI/Statements/'
S = 'FullLabeledLSI/Statements/'
TARGET_CODES = ['R01', 'R02', 'R03', 'R04', 'R08', 'R13',
                'S01', 'S02', 'S03', 'S04', 'S06', 'S07', 'S08', 'S09', 'S10',
                'S12', 'S13', 'S14', 'S15', 'S16', 'S17', 'S26']
SUPPORT = [
 ('SharpSymmetricLSI/Infra/Torus.lean', ['Torus','Config','haar','liftT','flat','unflat','IsSmoothT','IsSymmetric']),
 ('SharpSymmetricLSI/Infra/WeakGrad.lean', ['IsWeakGrad','HasWeakGrad','weakGrad','sqNorm','MemH1','dirichlet','MemH1C','weakGradC','gradSqC']),
 ('SharpSymmetricLSI/Infra/Entropy.lean', ['ent','var','fisherInfo','fisherInfoC']),
 ('SharpSymmetricLSI/Defs/D02_Hypotheses.lean', ['secondDirDeriv','Hyp']),
 ('SharpSymmetricLSI/Defs/D05_FreeEnergy.lean', ['potE','interE','freeEnergy','Fstar','gap','IsMinimizer']),
 ('SharpSymmetricLSI/Defs/D06_Dissipation.lean', ['densMeasure','convDens','convMeas','dissipation']),
 ('SharpSymmetricLSI/Defs/D07_rStar.lean', ['Admissible','rStar']),
 ('SharpSymmetricLSI/Defs/D08_Gibbs.lean', ['hamiltonian','partitionFn','gibbs']),
 ('SharpSymmetricLSI/Defs/D09_ParticleRates.lean', ['energy','rSym','rAll','lamSym','lamAll']),
 ('SharpSymmetricLSI/Defs/D13_Equilibrium.lean', ['MemL20','Top','secondVar','centeredKernel','Jfun','Ucentered','centeredPartition']),
 ('SharpSymmetricLSI/Defs/D16_GaussianLimit.lean', ['IsRefEigenbasis','lamShift','Tmat','IsInverseOfIPlus','IsCenteredGaussianCov','fluct','gammaRef','IsSecondChaos','diagMean','Uinf','Kinf','gammaInfOf']),
 ('SharpSymmetricLSI/Defs/D18_GaussianForm.lean', ['Cyl','eval','form','gaussForm','lamG']),
 ('SharpSymmetricLSI/Infra/Classical.lean', ['fourierCoeffT']),
 ('SharpSymmetricLSI/Infra/Heat.lean', ['w1infDist']),
 ('SharpSymmetricLSI/Defs/D12_Cosine.lean', ['aCos','expT','gCos','cosV','cosW','firstMode']),
 ('FullLabeledLSI/Defs/F01_Species.lean', ['Family','Family.bar','Family.Admissible','msGap','speciesDiss','msDiss','MsAdmissible','rMs']),
 ('FullLabeledLSI/Defs/F02_Constants.lean', ['rLS','poincareConst','bRate']),
 ('FullLabeledLSI/Defs/F03_RelFisher.lean', ['score','relFisher']),
 ('FullLabeledLSI/Defs/F06_Hybrid.lean', ['polyEval','SpectralCoeff','infl','retained','lowCount','hybMeasure','hybFactor','hybEval','Zlow','Glow']),
 ('SharpSymmetricLSI/Statements/R06_Upper_Bound.lean', ['grad1W']),
 ('SharpSymmetricLSI/Statements/R13_Lemma_4_1.lean', ['elDensity']),
 ('SharpSymmetricLSI/Statements/R02_Prop_2_1.lean', ['HasPosLipDensity','EquilibriumConclusion']),
 ('SharpSymmetricLSI/Statements/R01_Theorem_1_1.lean', ['FiniteNConclusion']),
 ('SharpSymmetricLSI/Statements/R03_Prop_2_2.lean', ['DefectiveConclusion']),
 ('SharpSymmetricLSI/Statements/R04_Prop_2_3.lean', ['CompactnessProperty','GaussianInputProperties','CompactnessConclusion','CompactnessExistsConclusion']),
 ('FullLabeledLSI/Statements/S01_Theorem_1_1.lean', ['FiniteNConclusionAll']),
 ('FullLabeledLSI/Statements/S03_Prop_2_2.lean', ['DefectiveConclusionAll']),
 ('FullLabeledLSI/Statements/S04_Prop_2_3.lean', ['BoundedComparison']),
 ('FullLabeledLSI/Statements/S12_Cor_8_1.lean', ['AgreementCriterion']),
 ('FullLabeledLSI/Statements/S14_Linearization.lean', ['IsLinFamily','hBar','linFamily','linGapForm','linDissForm']),
 # Keep the first use of the division proof cached by Lean for Nonvacuous.
 ('FullLabeledLSI/Nonvacuity/Prop82/Model.lean', ['mfRate','entropy','realGap','Nonvacuous']),
]


def mask_comments(text):
    """Keep offsets/newlines while masking nested Lean comments and strings."""
    chars = list(text)
    i = 0
    depth = 0
    in_string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                chars[i:i+2] = '  '; depth += 1; i += 2
            elif text.startswith('-/', i):
                chars[i:i+2] = '  '; depth -= 1; i += 2
            else:
                if text[i] != '\n': chars[i] = ' '
                i += 1
        elif in_string:
            if text[i] == '\\':
                chars[i] = ' '
                if i+1 < len(text): chars[i+1] = ' '
                i += 2
            elif text[i] == '"':
                chars[i] = ' '; in_string = False; i += 1
            else:
                if text[i] != '\n': chars[i] = ' '
                i += 1
        elif text.startswith('/-', i):
            chars[i:i+2] = '  '; depth = 1; i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0: j = len(text)
            chars[i:j] = ' ' * (j-i); i = j
        elif text[i] == '"':
            chars[i] = ' '; in_string = True; i += 1
        else:
            i += 1
    return ''.join(chars)


COMMAND = re.compile(
    r'^(?P<attrs>(?:@\[[^\n]*\]\s*)*)'
    r'(?P<prefix>(?:(?:noncomputable|private|protected|unsafe)\s+)*)'
    r'(?P<kind>def|abbrev|structure|class|instance|theorem|lemma|opaque|'
    r'namespace|section|end|variable|open|set_option|attribute|noncomputable)\b', re.M)
DECL_KINDS = {'def','abbrev','structure','class','instance','theorem','lemma','opaque'}


def commands(path):
    text = path.read_text()
    masked = mask_comments(text)
    hits = list(COMMAND.finditer(masked))
    ns = []
    stack = []
    result = []
    for i, hit in enumerate(hits):
        start = hit.start()
        stop = hits[i+1].start() if i+1 < len(hits) else len(text)
        last = len(masked[start:stop].rstrip())
        body = text[start:start+last]
        code = masked[start:start+last]
        kind = hit.group('kind')
        name = None
        if kind in DECL_KINDS:
            after = masked[hit.end():stop].lstrip()
            if not (kind == 'instance' and after.startswith(':')):
                m = re.match(r'([^\s({\[:]+)', after)
                name = m.group(1) if m else None
        doc = ''
        before = text[:start].rstrip()
        if before.endswith('-/'):
            doc_start = before.rfind('/--')
            if doc_start >= 0 and not before[doc_start+3:-2].count('/-!'):
                candidate = before[doc_start:]
                if mask_comments(candidate).strip() == '': doc = candidate
        result.append({'kind':kind,'body':body,'masked':code,'name':name,'doc':doc,
                       'namespace':'.'.join(ns),'line':text.count('\n',0,start)+1})
        if kind == 'namespace':
            name = code[code.index('namespace')+len('namespace'):].strip().split()[0]
            stack.append(('namespace',len(ns))); ns.extend(name.split('.'))
        elif kind == 'section': stack.append(('section',len(ns)))
        elif kind == 'end':
            if stack:
                _, length = stack.pop(); ns = ns[:length]
    return result


def selected_path(code):
    base = LEAN / (R if code.startswith('R') else S)
    return next(base.glob(code + '_*.lean'))


def module_fragment(rel, selected):
    """Retain exact selected declaration bodies and their original local context."""
    parts = []
    records = commands(LEAN / rel)
    selected = set(selected)
    found = set()
    pending_classical = None
    for item in records:
        kind, body = item['kind'], item['body']
        if kind == 'open' and body.strip().endswith(' in'):
            pending_classical = body
        elif kind in DECL_KINDS:
            keep = item['name'] in selected
            # Haar's elementary instance is needed by the concrete Gaussian basis.
            if rel.endswith('/Infra/Torus.lean') and kind == 'instance': keep = True
            if keep:
                if pending_classical: parts.append(pending_classical)
                if item['doc']: parts.append(item['doc'])
                parts.append(body)
                if item['name']: found.add(item['name'])
            pending_classical = None
        elif kind in {'namespace','section','end','variable','open'}:
            parts.append(body)
            pending_classical = None
    if selected - found:
        raise RuntimeError(f'{rel}: missing {selected-found}')
    return '\n\n'.join(parts) + '\n'


def split_signature(item):
    text, mask = item['body'], item['masked']
    name = item['name']
    m = re.search(r'\b(?:theorem|lemma)\s+'+re.escape(name)+r'\b', mask)
    start = m.end()
    depths = {'(':0,'{':0,'[':0}
    pairs = {')':'(', '}':'{', ']':'['}
    colon = assign = None
    i = start
    while i < len(mask):
        ch = mask[i]
        if ch in depths: depths[ch] += 1
        elif ch in pairs: depths[pairs[ch]] -= 1
        elif ch == ':' and not any(depths.values()):
            if mask[i:i+2] == ':=':
                assign = i; break
            if colon is None: colon = i
        i += 1
    if colon is None or assign is None:
        raise RuntimeError('Cannot parse theorem signature: '+name)
    binders = text[start:colon].strip()
    conclusion = text[colon+1:assign].strip()
    # d is the only outer variable in the chosen statement modules.
    has_outer_d = bool(re.search(r'\bd\b', mask[start:assign])) and not bool(
        re.search(r'[({]\s*d\s*:', mask[start:colon]))
    outer = '{d : ℕ}' if has_outer_d else ''
    all_binders = ' '.join(x for x in [outer, binders] if x)
    body = ('∀ '+all_binders+',\n    '+conclusion) if all_binders else conclusion
    return body


def main():
    support_chunks = []
    sources = []
    for rel, names in SUPPORT:
        # Preserve the scope boundary of each original module, including scoped notation.
        support_chunks.append(f'/-! ## Definitions from `{rel}` -/\n\n'
                              + 'run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}\n\nsection\n\n'
                              + module_fragment(rel,names) + '\n\nend\n')
        sources.append({'path':'lean/'+rel,'sha256':hashlib.sha256((LEAN/rel).read_bytes()).hexdigest(),
                        'declarations':names})
    specs = []
    targets = []
    imports = []
    target_files = [(code, selected_path(code), None) for code in TARGET_CODES]
    target_files.append(('R30', LEAN/'SharpSymmetricLSI/Statements/R30_Gibbs_Compactness.lean', {'gibbs_compactness'}))
    target_files.append(('NV01', LEAN/'FullLabeledLSI/Nonvacuity/Prop82/Final.lean', {'nonvacuous','prop82_applies'}))
    for code, path, selected_theorems in target_files:
        rel = path.relative_to(LEAN).as_posix()
        imports.append(rel[:-5].replace('/','.'))
        for item in commands(path):
            if item['kind'] not in {'theorem','lemma'}: continue
            if selected_theorems is not None and item['name'] not in selected_theorems: continue
            original = item['namespace']+'.'+item['name']
            target = code+'_'+item['name']
            spec = target+'_statement'
            specs.append(f'/-- Target `{original}`. -/\ndef {spec} : Prop :=\n  {split_signature(item)}\n')
            targets.append({'name':NAMESPACE+'.'+target,'statement':NAMESPACE+'.'+spec,
                            'original':original,'source':'lean/'+rel,'source_line':item['line'],
                            'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest()})
    shared = '\n\n'.join(specs)
    preamble = '''/-!
# Sharp mean-field log Sobolev rates: independent challenge

This file imports only Mathlib. All mathematical definitions below are copied
from the distributed formalisation. The theorem statements retain its exact
hypotheses and domains. The only proof holes are the explicitly listed targets
at the end. No target conclusion is encoded as an assumed input.

The 38 targets cover the sharp symmetric and unrestricted limits, equilibrium
and coercivity, variational recovery, defective inequalities, Gaussian
compactness, joint replacement, bounded-observable comparison, and the principal comparison and
example results, including the existence of a smooth cosine quotient optimiser.
Internal technical lemmas are left in the existing library.

Check this file against the pinned Mathlib revision in lakefile.toml. The
matching Solution.lean is a separate environment: it imports the original
proofs instead of redeclaring these mathematical definitions. Do not import
Challenge into Solution.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
'''
    context = f'''\nopen MeasureTheory InformationTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff Real ComplexConjugate BoundedContinuousFunction
open SharpLSI SharpLSI.FL SharpLSI.FL.Prop82

namespace {NAMESPACE}
'''
    challenge = ('import Mathlib\n\n'+preamble+'\n'+'\n'.join(support_chunks)
                 + '\nrun_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}\n'
                 + context+'\n'+shared+'\n\n/-! ## Proof targets -/\n\n')
    solution = '\n'.join('import '+m for m in dict.fromkeys(imports))+'''\n\n/-!
# Solutions for the independent sharp mean-field LSI challenge

The mathematical objects and target propositions are exactly those in
Challenge.lean. Imported original definitions replace the identical copies in
the challenge. Each target is discharged by its existing formalised proof.
No mathematical source file or previously proved theorem is changed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
'''+context+'\n'+shared+'\n\n/-! ## Verified proof targets -/\n\n'
    for entry in targets:
        short = entry['name'].split('.')[-1]
        spec = entry['statement'].split('.')[-1]
        challenge += f'theorem {short} : {spec} := by\n  sorry\n\n'
        solution += f'theorem {short} : {spec} := by\n  exact @{entry["original"]}\n\n'
    challenge += f'end {NAMESPACE}\n'
    solution += f'end {NAMESPACE}\n'
    (PACKAGE/'Challenge.lean').write_text(challenge)
    (PACKAGE/'Solution.lean').write_text(solution)
    manifest = {'format_version':1,'challenge':'lean/comparator/Challenge.lean','solution':'lean/comparator/Solution.lean',
                'mathlib_only_challenge':True,'target_count':len(targets),
                'scope':'Selected main paper exports; no theorem statements or definitions changed.',
                'targets':targets,'copied_definition_sources':sources,
                'comparator':{'theorem_names':[x['name'] for x in targets],'definition_names':[]},
                'notes':['Only listed challenge theorems contain intentional sorry holes.',
                         'Solution imports the original checked proofs; it does not import Challenge.',
                         'Source provenance is recorded, not a fresh compilation or kernel-check certificate.']}
    (PACKAGE/'challenge-targets.json').write_text(json.dumps(manifest,indent=2,ensure_ascii=False)+'\n')
    print(f'Created {len(targets)} targets, {sum(len(x[1]) for x in SUPPORT)} copied definitions.')
    print(f'Challenge: {len(challenge.splitlines())} lines. Solution: {len(solution.splitlines())} lines.')

if __name__ == '__main__': main()
