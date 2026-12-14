#!/usr/bin/env python3
"""Build and replay the quartic algebra and complete-splitting inputs on prepared Lean 4.33.

Sources are read in place from the pinned checkout and AINTLIB. Run from any
directory after preparing the normal external verifier. No network access is needed.

Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo, OpenAI Codex
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

PROJECT = Path(__file__).resolve().parents[2]
PREPARED = PROJECT / '.lake/shiu-check'
UPSTREAM = PREPARED / 'source/src/latest'
AINTLIB = UPSTREAM / '.lake/packages/AINTLIB'
BIN = PREPARED / 'elan/toolchains/leanprover--lean4---v4.33.0/bin'
INPUTS = {
    'ErdosProblems.Erdos980.NaturalChebotarev.SplitTransfer.Transfer':
        'Erdos980.NaturalChebotarev.SplitTransfer.splitPrimeCount_isEquivalent',
    'research.external.IntegralPolynomialSplitting':
        'RokickiConstant.IntegralSplitting.exists_finite_badPrimes_split_iff',
    'research.QuarticRadicalIndependence':
        'RokickiConstant.QuarticNonresidue.four_dvd_exponents_of_gaussian_fourth',
    'research.external.QuarticMixedDegree':
        'RokickiConstant.QuarticNonresidue.mixed_radical_degree',
    'research.external.QuarticPolynomialDegree':
        'RokickiConstant.QuarticNonresidue.absolute_mixed_degree',
    'research.external.QuarticSplittingLaw':
        'RokickiConstant.QuarticNonresidue.finiteSplittingLaw',
    'research.external.QuarticLeastValues':
        'RokickiConstant.QuarticNonresidue.leastValues_bias_reversal',
}


def check_revision(directory, expected):
    actual = subprocess.check_output(
        ['git', '-C', directory, 'rev-parse', 'HEAD'], text=True).strip()
    if actual != expected:
        raise RuntimeError(f'{directory} is at {actual}, expected {expected}')


def imports(source):
    for line in source.read_text().splitlines():
        match = re.match(r'^(?:(?:public|private|meta) )*import ([\w.]+)', line)
        if match:
            yield match[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--octic', action='store_true', help='also rebuild and replay the octic least-value law')
    parser.add_argument('--dyadic', action='store_true', help='also rebuild and replay the all-dyadic family')
    parser.add_argument('--sextic', action='store_true', help='also rebuild and replay the sixth-power family')
    parser.add_argument('--tenth', action='store_true', help='also rebuild the ramified tenth-power law')
    parser.add_argument('--forty-two', action='store_true', help='also replay the joint signs at 3 and 7')
    parser.add_argument('--even-squares', action='store_true', help='replay the all-even quadratic law')
    args = parser.parse_args()
    inputs = {} if args.even_squares else dict(INPUTS)
    if args.even_squares:
        inputs['research.SparseDeletion'] = 'RokickiConstant.SparseDeletion.transferLaw_proof'
        inputs['research.SparseSample'] = 'RokickiConstant.SparseDeletion.sampleLaw_proof'
        for module, theorem in [
            ('Rotation', 'odd_power_matches'),
            ('Frobenius', 'exists_power_frobenius'),
            ('Kernel', 'nonsquare_in_radical_field'),
            ('Witness', 'separating_prime'),
            ('Polynomial', 'degree_step'),
            ('Density', 'positive_density'),
            ('Signs', 'signLaw_proof'),
            ('Fresh', 'least_fresh'),
            ('Ranks', 'class_density'),
            ('Bias', 'affine_mass'),
            ('Least', 'higherEvenLaw_proof'),
            ('Collisions', 'collision_iff'),
            ('Range', 'globalLaw_proof'),
            ('Relations', 'spanLaw_proof'),
            ('Cantor', 'downward_irrational'),
            ('Cutoff', 'cutoff_bounds'),
            ('Frequency', 'frequencyLaw_proof'),
            ('Orbit', 'orbitLaw_proof'),
            ('PeriodicMean', 'periodic_limit'),
            ('Period', 'decided_period'),
            ('CellBounds', 'undecided_bound'),
            ('Cells', 'cellLaw_proof'),
            ('Product', 'initial_singleton'),
            ('CRT', 'initial_limit'),
            ('Stream', 'readStream_residues'),
            ('Cylinder', 'cylinder_limit'),
            ('Measurable', 'readStream_measurable'),
            ('Continuity', 'readStream_close'),
            ('Weak', 'weakLimit_biasMeasure'),
            ('Support', 'biasMeasure_support'),
            ('Weights', 'summable_charge'),
            ('Sparse', 'bounded_sparse'),
            ('Carrier', 'ae_primeSample'),
            ('Sample', 'normalityLaw_proof'),
            ('Variance', 'hits_variance'),
            ('Concentration', 'missed_lower'),
            ('Insertion', 'restore_ne'),
            ('Translation', 'disjoint_shifts'),
            ('Envelope', 'excess_zero'),
            ('NoAtoms', 'typical_sample'),
            ('Cover', 'patch_diam'),
            ('Dimension', 'carrier_dimension'),
            ('Distribution', 'distributionLaw_proof'),
            ('Boundary', 'boundaryLaw_proof'),
            ('Separation', 'separationLaw_proof'),
        ]:
            inputs['research.external.EvenSquare' + module] = 'RokickiConstant.EvenSquares.' + theorem
    if args.octic or args.dyadic:
        inputs['research.external.OcticPositiveSplitting'] = 'RokickiConstant.DyadicNonresidue.octicSplitting'
        inputs['research.external.OcticLeastValues'] = 'RokickiConstant.DyadicNonresidue.octic_leastValueBiasLaw'
    if args.dyadic:
        inputs['research.external.DyadicPositiveDegree'] = 'RokickiConstant.DyadicNonresidue.dyadic_positive_degree'
        inputs['research.external.DyadicPositiveSplitting'] = 'RokickiConstant.DyadicNonresidue.dyadicSplitting'
        inputs['research.external.DyadicLeastValueFamily'] = 'RokickiConstant.DyadicNonresidue.dyadic_leastValueBiasLaw'
    if args.sextic:
        inputs['research.CrossBaseBias'] = 'RokickiConstant.CrossBase.octic_lt_sextic_lt_quartic'
        inputs['research.SexticRadicals'] = 'RokickiConstant.SexticNonresidue.six_dvd_exponent_of_cyclotomic'
        inputs['research.external.SexticEligibility'] = 'RokickiConstant.SexticNonresidue.sextic_eligibility_density'
        inputs['research.external.SexticPositiveSplitting'] = 'RokickiConstant.SexticNonresidue.sexticSplitting'
        inputs['research.external.SexticLeastValues'] = 'RokickiConstant.SexticNonresidue.leastValueBiasLaw_proof'
    if args.tenth:
        inputs['research.TenthPowerSquares'] = 'RokickiConstant.TenthNonresidue.isSquare_five'
        inputs['research.external.TenthPositiveSplitting'] = 'RokickiConstant.TenthNonresidue.tenthSplitting'
        inputs['research.external.TenthLeastValuesClosed'] = 'RokickiConstant.TenthNonresidue.leastValueBiasLaw_proof'
    if args.forty_two:
        prefix = 'RokickiConstant.FortyTwoNonresidue.'
        inputs['research.FortyTwoSquares'] = prefix + 'both_patterns_occur'
        inputs['research.external.FortyTwoWitness'] = prefix + 'separating_prime'
        inputs['research.external.FortyTwoFrobenius'] = prefix + 'nonsquare_of_residue'
        inputs['research.external.FortyTwoDegree'] = prefix + 'positiveTests_degree'
        inputs['research.external.FortyTwoDensity'] = prefix + 'jointSquareLaw_proof'
        inputs['research.external.FortyTwoPatterns'] = prefix + 'pattern_degree'
        inputs['research.external.FortyTwoSigns'] = prefix + 'independentSquareLaw_proof'
        inputs['research.external.FortyTwoRanks'] = prefix + 'leastSquareLaw_of_independent'
        inputs['research.external.FortyTwoLeast'] = prefix + 'leastSquareLaw_proof'
    check_revision(PREPARED / 'source', '8822f7ddef30fadbd92e1c6ab4ed897af356af5e')
    check_revision(AINTLIB, '1c1c74664e40071c2c2165bc55ca2616a67ccd6b')
    sources = [PROJECT, UPSTREAM, UPSTREAM / 'ErdosProblems/Erdos980/External',
               *sorted((AINTLIB / 'projects').iterdir())]
    libs = sorted((UPSTREAM / '.lake/packages').glob('*/.lake/build/lib/lean'))
    libs.extend(sorted((UPSTREAM / '.lake/packages').glob('*/*/.lake/build/lib/lean')))
    libs.append(UPSTREAM / '.lake/build/lib/lean')
    adapter = PREPARED / 'adapter/build'
    scratch = PROJECT / '.lake/scratch'
    scratch.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch, prefix='quartic-replay-') as tmp:
        out = Path(tmp)
        env = dict(os.environ, LEAN_SYSROOT=str(BIN.parent),
                   PATH=f'{BIN}:{os.environ["PATH"]}',
                   LEAN_PATH=os.pathsep.join(map(str, [out, *libs])))
        # Lean resolves a namespace from the first root containing that directory.
        # The external irrationality adapter reuses the pinned Erdős 6 objects.
        erdos = out / 'ErdosProblems'
        erdos.mkdir()
        (erdos / 'Erdos6').symlink_to(libs[-1] / 'ErdosProblems/Erdos6')
        done = set()

        def build(module):
            if module in done:
                return
            rel = Path(*module.split('.'))
            obj = rel.with_suffix('.olean')
            quartic = module.startswith(('research.Quartic', 'research.external.Quartic',
                                         'research.external.IntegralPolynomialSplitting',
                                         'research.Dyadic', 'research.Octic', 'research.RelativePrimeDensity',
                                         'research.external.Octic', 'research.external.Dyadic',
                                         'research.external.LeastOddPrimeRank', 'research.Sextic',
                                         'research.external.Sextic', 'research.Tenth', 'research.external.Tenth',
                                         'research.FortyTwo', 'research.external.FortyTwo',
                                         'research.SparseDeletion', 'research.SparseSample',
                                         'research.external.EvenSquare', 'research.external.EvenFailureRanks'))
            rebuild = quartic or ((args.sextic or args.tenth) and module == 'research.CrossBaseBias')
            if not rebuild and (adapter / obj).is_file():
                # Cached project modules share a Lean namespace with our fresh results.
                # Mirror their object files into the overlay so package resolution finds both.
                for sibling in (adapter / obj).parent.glob(f'{obj.stem}.*'):
                    target = (out / obj).parent / sibling.name
                    if not target.exists():
                        target.parent.mkdir(parents=True, exist_ok=True)
                        target.symlink_to(sibling)
                src = PROJECT / rel.with_suffix('.lean')
                if src.is_file():
                    for dep in imports(src):
                        build(dep)
                done.add(module)
                return
            if any((root / obj).is_file() for root in libs):
                return
            src = next((root / rel.with_suffix('.lean') for root in sources
                        if (root / rel.with_suffix('.lean')).is_file()), None)
            if src is None:
                raise FileNotFoundError(f'Prepared dependencies lack module {module}')
            for dep in imports(src):
                build(dep)
            (out / obj).parent.mkdir(parents=True, exist_ok=True)
            print(f'Checking {module}', flush=True)
            subprocess.run([BIN / 'lean', '-o', out / obj, src],
                           cwd=PROJECT, env=env, check=True)
            done.add(module)

        for module, theorem in inputs.items():
            build(module)
            caller = out / 'AxiomCheck.lean'
            caller.write_text(f'import {module}\n#print axioms {theorem}\n')
            report = subprocess.check_output([BIN / 'lean', caller], cwd=PROJECT,
                                             env=env, text=True)
            print(report, end='', flush=True)
            expected = f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if ' '.join(report.split()) != expected:
                raise RuntimeError(f'Unexpected axiom report for {theorem}')
            subprocess.run([BIN / 'leanchecker', '-v', module], cwd=PROJECT,
                           env=env, check=True)


if __name__ == '__main__':
    main()
