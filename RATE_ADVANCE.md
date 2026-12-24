# Fixed-profile Behrend 4c rate refinement and erratum

Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)) · 24 December 2026

**Status:** Numerical certificate supplement, not independently refereed and not
a complete new formalization of the continuum tower. This supplement preserves
the original v1.0.0 release and credits the finite and analytical ingredients
of Zachary J. Lewis's [two-regime tower](https://github.com/ZachL111/erdos-142/tree/98fc98548185f391bccb8c0db36ca92de371645b/two-regime-tower)
and tower interpolation framework.

## Statement and exact scope

Let the original finite profile, interval geometry and positive height
witness be unchanged. Let `g_i` be the row gain, `u_i > 0` the row upper cost,
`h_i >= 0` the integer height, `S = 10^24` the height scale, and `I_i` the
normalized incoming integral. With original base rate
`λ = 580518527690/10^12`, the finite strict inequalities are

    g_i + I_i + λ u_i - μ (u_i + h_i/S) > 0.

Their largest permissible rate for this fixed data is the minimum of the
row ratios

    (g_i + I_i + λ u_i)/(u_i + h_i/S).

In the conservative integer representation of the original 32,768 rows,
the minimum occurs at zero-based index 16,384 and equals

    215265656373667726966128400641374719
    / 370816168558799850190950000000000000.

Therefore the rational candidate

    μ = 580518528116805469013 / 10^21

is strictly admissible for all the fixed numerical inequalities. Increasing
its numerator by two fails the binding constraint. This rate is also checked
in the original rational verifier's row arithmetic. This is a refinement
within the fixed certificate, not a claim of optimality over other profiles
or over the full construction family.

Using a rigorous rational atanh-series enclosure of the logarithms, the
derived binary expression satisfies

    2.5053318842698251791 < sqrt(8 log2(1/μ)) < 2.5053318842698251792.

The previous rate 0.5805185281168 gives the expression in
(2.5053318842698468792, 2.5053318842698468793).
The improvement is about 2.17 × 10^-14; it does not represent a structural
change of the tower. If the cited continuum and integer-set transfer applies
to these exact inequalities as in the original construction, it gives the
candidate upper bound C4c < 2.5053318842698251792.

## Correction to version 1.0.0

The frozen paper's abstract and Track A interval, README, statement-fidelity
table and original verifier message used “C4c lies in” a narrow decimal
interval. The calculation actually encloses only the particular upper-bound
expression sqrt(8 log2(1/μ)). The unknown C4c is at most that expression under
the transfer, and may be strictly smaller. The interval's lower endpoint is
**not** a lower bound on C4c. The equivalent issue affects the natural-log
expression sqrt(8 ln(1/μ)). This addendum is the correction to the immutable
v1.0.0 monograph, source and release artefacts, which are retained for
reproducibility.

### Further mathematical corrections (24 December 2026)

The frozen paper, Section 2 (source line 81), contains an extra factor of
ln(2) under the square root in the natural-log conversion. For any
0 < μ < 1, put B = sqrt(8 log2(1/μ)). Then

    2^(-B sqrt(log2 N)) = exp(-B sqrt(ln 2) sqrt(ln N)),
    B_nat = B sqrt(ln 2) = sqrt(8 ln(1/μ)).

The numerical natural-log enclosure already uses the correct expression.
This is a typographical formula correction, not a change to the certificate,
numerical enclosure, or unknown extremal constant.

A previous version of this addendum incorrectly substituted Erdős Problem #3
for #142. The frozen monograph's definition of #142 was correct: determine
an asymptotic formula f_k(N) for the extremal function r_k(N), such that
r_k(N)/f_k(N) tends to 1. See the
[formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/142.lean).
The divergent reciprocal-sum question is the distinct
[Problem #3](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/3.lean).
Known nontrivial asymptotic upper bounds for r_k exist; the unresolved
asymptotic formula and improvements are not the nonexistence of upper bounds.

The stronger v65 numerical claim must not be read as an unconditional formal
proof of the extremal constant itself. A finite row certificate establishes a
numerical residual inequality. The actual continuous operator domination,
volume growth, and integer transfer must be connected at the same rate.
The Lean code and archived paper are unmodified; the new statement is part
of this dated erratum.

## Reproducible evidence

The original checked release commit is
67b940d126e6a5996c187634c2cc902e290dd00e.
The original profile and finite certificate are SHA-256 pinned:

- profile: 911e5b8f12e5731356e8907ee95b1b401d7da229da88fca37f307ea98b1aa86b
- certificate: aa4a4cf7fbceaeda367a0d4beeeaea6c7b76bc745ae96fd87b6c1b50dff2353e

The separate checker reconstructs exact rational rows, decodes Lean integer
rows and all three height leaf vectors, verifies pointwise conservative
bounds, independently computes integer prefix sums, confirms strict
residuals at the new rate, and rejects five corruption controls. It uses only
the Python standard library's exact integers and Fraction.

    python3 -I -B scripts/verify_4c_rate_advance.py
    lake build Tower4c
    lake env lean Tower4c/RateAdvance.lean

The Lean supplement certifies exact rate and conversion arithmetic plus the
256-row slice that contains the binding row, using the original integer data.
It does not yet claim a complete fresh Lean replay of all 32,768 inequalities
at the new rate. The original Stage-2 verification can be repeated with the
pinned upstream verifier hash and commands in REPLICATION.md (the upstream
source is not vendored). The continued reliance on the mathematical
continuum-to-integer derivation is explicit.

An external review should examine that derivation, including the actual
progression-free construction, state and trim conditions, before treating the
new result as an independently confirmed catalogue entry. The actual C4c
lower bound is not improved. No new publication, registry identifier or
priority claim is made by this supplement.

## Attribution and assistance

The proof architecture and profile follow Lewis's prior two-regime tower
and interpolation research, with subsequent refinements in the original
Donahue campaign. The present increment is an AI-assisted numerical
certificate replay/refinement under the author's direction.
