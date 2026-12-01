# CKMA formalization

The library represents **238 of the 603 selected gaps** in [GAPS.md](GAPS.md),
including 56 of the 59 entries of [GAPS_EASY.md](GAPS_EASY.md). Four further entries
(21.11, 26.54, 28.2 and 37.30, three of them from GAPS_EASY.md) are theorems of the pinned
TauCeti and have no local declaration. The entry statuses are
18 statements, 86 partial interfaces, 134 proved entries, 4 upstream entries and
361 entries without a local statement. These units are catalogue entries,
not individual Lean declarations.

A target containing `sorry` is admitted. A partial interface records precisely the
represented clauses and the remaining scope; it does not establish the omitted
clauses. [formalization.json](formalization.json) records all 603 stable identifiers,
the selected declarations, their source locations, source hashes and audited axiom
dependencies. The coverage inventories retain their own library baselines and count
rules; this document describes the compiled local formalization.

## Layout and mathematical conventions

[CKMA.lean](CKMA.lean) re-exports [analysis](CKMA/Analysis.lean),
[probability](CKMA/Probability.lean), [dynamics](CKMA/Dynamics.lean) and
[measure theory](CKMA/MeasureTheory.lean). All authored mathematical constants use
the `CKMA` namespace. Files are organized by subject, with catalogue identifiers in
docstrings and the index. Every implementation module has a mathematical summary
and exposes its concrete public definitions for use by downstream proofs.

Common foundation modules include scalar-parametrized Hilbert carriers in
[HilbertModel.lean](CKMA/Analysis/InnerProductSpace/HilbertModel.lean), smooth
capacity tests in [Cutoff.lean](CKMA/Analysis/Potential/Cutoff.lean), and
[flow](CKMA/Dynamics/Flow/Basic.lean) and [bounded-orbit](CKMA/Dynamics/Orbit/Basic.lean)
interfaces. The principal operator, matrix and trace APIs use `RCLike` scalars where
the mathematics is uniform over the real and complex fields.

The canonical Brownian measure is stated on the Borel space of continuous paths;
continuous modifications of arbitrary pre-Brownian processes are separate results.
Ordered random-series convergence is distinguished from unconditional summability.
Normal summability includes boundedness on compact sets, density-zero predicates
record finite small-ball masses, and genuine inverse poles have positive order and
nonzero analytic regularization. Fourier, entropy, Haar and Lévy conventions are
specified in their module headers.

Interpolation couples, the `K`-method and the complex method are TauCeti's
`CompatibleCouple` spaces. Bergman carriers have concrete gauges and theorem interfaces;
a complete bundled normed-space API for them is a separate mathematical construction.
Weak equations use actual weak derivatives and explicit representative conventions.
Finite-dimensional normal eigenbases are supplied in the real/complex conditional
Hoffman–Wielandt interface; unconditional existence for normal operators is a complex
statement. The scope list below records these distinctions entry by entry.

## Completed proofs and admissions

The public inventory has **3764 declarations**, comprising 2120 theorems, 794 lemmas
and 850 definitions, abbreviations or structures. **39** depend on `sorryAx`.
Of these, 33 contain an explicit proof hole and 6 inherit an admitted dependency.
No private helper contains an admission.
The other **3725** public declarations use only standard axioms.
Every lemma, definition, abbreviation and structure is free of `sorryAx`. The
standard axioms are `propext`, `Classical.choice` and `Quot.sound`, or subsets of
these.

The fully proved selected entries are:

- **04.39 Duality**.
- **05.7 Baire classification of derivatives**.
- **05.10 Denjoy–Young–Saks theorem**.
- **05.30 Approximate continuity**.
- **05.31 Rectangular differentiation**.
- **05.33 Kirszbraun's theorem**.
- **06.1 Kolmogorov extension theorem**.
- **06.23 Kolmogorov three-series theorem**.
- **06.34 Lindeberg–Feller theorem**.
- **06.36 Berry–Esseen bound**.
- **06.51 Lévy–Khintchine formula**.
- **06.60 Cramér's theorem**.
- **06.61 Sanov's theorem**.
- **06.62 Varadhan's integral lemma**.
- **07.4 Bernstein's inequality**.
- **07.6 Equivalent sub-Gaussian descriptions**.
- **07.17 Gaussian logarithmic Sobolev inequality**.
- **07.33 Symmetrization**.
- **07.43 Hanson–Wright inequality**.
- **07.47 Johnson–Lindenstrauss lemma**.
- **08.1 Brownian construction and continuous modification**.
- **08.3 Strong Markov property**.
- **08.4 Reflection principle**.
- **08.7 Quadratic variation**.
- **09.21 Young's integration theorem**.
- **09.22 Sewing lemma**.
- **10.5 Birkhoff pointwise theorem**.
- **10.7 Kingman's subadditive theorem**.
- **10.9 Rokhlin tower lemma**.
- **11.9 Newton and Maclaurin inequalities**.
- **11.22 Hardy–Littlewood–Pólya characterization**.
- **11.24 Karamata's inequality**.
- **11.32 Discrete Hardy inequality**.
- **11.37 Hilbert's integral inequality**.
- **11.38 Carleman's inequality**.
- **12.9 Choquet representation**.
- **12.21 Subdifferential sum rule**.
- **12.32 Everywhere-defined proximal mapping**.
- **12.39 Fenchel–Rockafellar duality**.
- **12.40 Slater and KKT conditions**.
- **12.45 Ekeland variational principle**.
- **12.50 Clarke gradient representation**.
- **13.7 Cauchy interlacing**.
- **13.8 Weyl inequalities**.
- **13.10 Hoffman–Wielandt inequality**.
- **13.13 Von Neumann trace inequality**.
- **13.18 Eckart–Young–Mirsky theorem**.
- **14.40 Nash inequality**.
- **15.28 Eberlein–Šmulian theorem**.
- **15.29 James compactness theorem, sufficiency**.
- **15.33 Uniform convexity of $L^p$**.
- **16.13 Bipolar theorem for dual pairs**.
- **17.23 Dunford–Pettis compactness in $L^1$**.
- **17.54 Pietsch domination theorem**.
- **19.5 Band projections**.
- **20.19 Gleason–Kahane–Żelazko theorem**.
- **20.23 Shilov boundary theorem**.
- **20.40 Wiener lemma**.
- **21.16 Discrete spectrum of self-adjoint operators**.
- **21.23 Trace and cyclicity**.
- **21.26 Wold decomposition**.
- **21.30 Unitary dilation theorem**.
- **21.37 Commutant lifting**.
- **22.19 First representation theorem**.
- **22.22 KLMN theorem**.
- **22.32 Kato–Rellich theorem: cores**.
- **23.65 Free central limit theorem**.
- **23.68 R-transform linearization**.
- **24.17 Trotter–Kato approximation**.
- **24.18 Chernoff product formula**.
- **24.20 Analytic generation theorem**.
- **24.35 Analytic spectral mapping**.
- **24.39 Gearhart–Prüss theorem**.
- **24.52 Crandall–Liggett generation**.
- **25.3 Hilbert–Schmidt kernels**.
- **25.8 Mercer theorem**.
- **25.23 Abel inversion**.
- **25.47 Collectively compact approximation theorem**.
- **26.31 Quasicontinuity**.
- **26.42 Bourgain–Brezis–Mironescu limit**.
- **27.35 Hilbert transform as a principal-value integral**.
- **29.58 Shannon sampling theorem**.
- **29.61 Kadec's one-quarter theorem**.
- **29.68 Stable recovery from restricted isometry**.
- **31.17 Floquet theorem**.
- **31.20 Sturm separation and comparison**.
- **31.26 LaSalle invariance principle**.
- **31.38 Poincaré–Bendixson theorem**.
- **32.50 Wave Cauchy problem in energy spaces**.
- **32.52 Finite propagation speed**.
- **33.9 Higher integrability of the gradient**.
- **33.16 Interior Schauder estimate**.
- **33.23 Comparison and uniqueness**.
- **35.12 Brouwer fixed-point theorem**.
- **35.15 Kakutani–Fan–Glicksberg theorem**.
- **35.21 Browder–Göhde–Kirk theorem**.
- **35.32 Minty's range theorem**.
- **36.35 Mountain-pass theorem**.
- **38.20 Choquet properties**.
- **39.73 Self-similar attractors**.
- **40.63 Mittag–Leffler theorem**.
- **40.64 Weierstrass zero theorem**.
- **42.1 Hardy boundary realization beyond radial $H^2$ convergence**.
- **42.20 Carleson embedding theorem**.
- **42.24 Carleson interpolation theorem**.
- **42.26 Nevanlinna–Pick theorem**.
- **43.1 Grönwall area theorem**.
- **43.3 Koebe quarter theorem**.
- **43.5 Distortion theorem**.
- **43.21 Loewner–Kufarev equation**.
- **45.1 Hartogs separate analyticity**.
- **45.5 Hartogs extension**.
- **45.7 Weierstrass preparation**.
- **45.8 Weierstrass division**.
- **46.10 Koenigs linearization**.
- **46.11 Böttcher's theorem**.
- **47.13 Müntz–Szász theorem**.
- **47.17 Korovkin theorem**.
- **47.23 Bernstein derivative inequality**.
- **47.24 Markov inequality**.
- **47.35 Chebyshev interpolation stability**.
- **47.40 Newman's theorem**.
- **48.6 Real and simple zeros**.
- **48.32 Hamburger theorem**.
- **48.33 Stieltjes theorem**.
- **48.34 Hausdorff theorem**.
- **48.36 Moment Carleman criteria**.
- **49.13 Gauss equation**.
- **49.26 Second solution**.
- **49.30 Bessel generating function**.
- **49.36 Airy representation**.
- **50.6 Borel–Ritt theorem**.
- **50.23 Euler–Maclaurin formula**.
- **50.29 Karamata Tauberian theorem**.

The complete frame module proves bounded analysis, the operator and synthesis
criteria, reciprocal canonical-dual bounds and both unconditional expansions.
Entries 29.2 and 29.3 retain partial status because the explicit operator-order
equivalence and optimality of the bounds are not stated. Other supporting proofs
include proximal existence, subgradient characterization, firm nonexpansiveness and uniqueness,
Ekeland's extended-real variational principle,
AL-space monotone convergence, Hankel positivity,
near-best interpolation, asymptotic coefficient uniqueness, Koebe sharpness, Gauss's ODE and
regular singularities, the Mittag–Leffler exponential specialization and the
quantitative sub-Gaussian scale implications and centered MGF bounds. The bounded-operator
Birman–Schwinger kernel equivalence, the polydisc coefficient bound, and the fact that an
L² Riesz basis is a frame are also proved.

The public index excludes private proof helpers. The Varnavides count for progressions
of length at least four, `exists_pos_mul_sq_le_progressionCount_of_four_le`, is admitted, and
the progression count and the multiple recurrence theorem inherit it. The Gabor
critical-density corollary and the Mandelbrot
properties (through the admitted connectedness of the Mandelbrot set) retain admitted
dependencies.
The weak Euler–Lagrange equation derives the variation derivative from
differentiability of the Lagrangian and integrable local bounds; deriving those bounds from
growth conditions and obtaining the classical PDE are outside its conclusion.

## Toolchain, provenance and validation

The pins are Lean `v4.36.0`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and TauCeti
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. [CREDITS.md](CREDITS.md)
records the imported interfaces and adapted proof provenance. The library uses
`422` Lean modules and `173473` source lines. The largest file has `1360` lines.

The ordinary build is `lake build > /tmp/ckma-build.log 2>&1`. The checker
`python3 scripts/check_formalization.py` validates catalogue membership, locations,
source hashes and entry-module imports. Its `--check-lean` mode checks every source
with both implicit-variable options disabled; `--audit` records fresh transitive
axiom dependencies. After source edits, rebuild, refresh the index and repeat the
audit. The inventory scanner masks comments and strings before recognizing the
project's declaration syntax.

## Scope by catalogue entry

The following list includes every started entry and the upstream entries. `statement`
denotes a typed target, `partial` an explicitly limited interface, `proved` a selected entry
whose listed assertions have no admitted dependencies, and `upstream` an entry that is a
theorem of the pinned TauCeti, cited by name, with no local declaration.

- **04.39 Duality** — proved; [CKMA.MeasureTheory.Function.LpDuality](CKMA/MeasureTheory/Function/LpDuality.lean). σ-finite measure spaces and 1 ≤ p < ∞ with Hölder conjugate q, real or complex scalars; existence, uniqueness and the norm identity of the representing g ∈ L^q. The case p = 1 reduces to finite measures by a positive integrable weight.
- **05.7 Baire classification of derivatives** — proved; [CKMA.Analysis.Real.Baire](CKMA/Analysis/Real/Baire.lean). Open subsets of the real line, including disconnected sets and the empty set.
- **05.10 Denjoy–Young–Saks theorem** — proved; [CKMA.Analysis.Real.Dini](CKMA/Analysis/Real/Dini.lean). All finite real functions, with no measurability assumption, and exactly one of four extended Dini types almost everywhere. Left limits use negative increments in the same difference quotient.
- **05.30 Approximate continuity** — proved; [CKMA.Analysis.Real.ApproximateContinuity](CKMA/Analysis/Real/ApproximateContinuity.lean). Almost-everywhere measurable functions into a second-countable metric space, on a second-countable Borel metric space with a locally finite uniformly locally doubling measure, are approximately continuous almost everywhere. Finite measurable real functions with Euclidean volume are included.
- **05.31 Rectangular differentiation** — proved; [CKMA.Analysis.Real.RectangularDifferentiation](CKMA/Analysis/Real/RectangularDifferentiation.lean). The endpoint strong maximal inequality and almost-everywhere differentiation of the local L(log⁺L)^{d-1} class are proved in every dimension, for open axis-aligned rectangles with no eccentricity bound. In dimension at least two an integrable function fails to be differentiated on a set of positive measure. Positive integrals and maximal values retain infinity.
- **05.33 Kirszbraun's theorem** — proved; [CKMA.Analysis.Real.Kirszbraun](CKMA/Analysis/Real/Kirszbraun.lean). Exact Lipschitz constant on arbitrary subsets of a real inner-product domain into a complete real Hilbert target; empty subsets and zero constants are included.
- **06.1 Kolmogorov extension theorem** — proved; [CKMA.Probability.ProjectiveLimit](CKMA/Probability/ProjectiveLimit.lean). Unique probability projective limit of a consistent family of finite-dimensional probabilities on standard Borel coordinates, for an arbitrary index.
- **06.23 Kolmogorov three-series theorem** — proved; [CKMA.Probability.LimitTheorems.ThreeSeries](CKMA/Probability/LimitTheorems/ThreeSeries.lean). Ordinary sequence-order convergence, not unconditional Summable, for the random series and the truncated mean series; variances and probability tails have nonnegative summability.
- **06.27 Hartman–Wintner iterated-logarithm law** — statement; [CKMA.Probability.LimitTheorems.IteratedLogarithm](CKMA/Probability/LimitTheorems/IteratedLogarithm.lean). IID centered real variables of strictly positive finite variance; extended-real limsup/liminf and an index shift avoid small logarithm exceptions.
- **06.34 Lindeberg–Feller theorem** — proved; [CKMA.Probability.LimitTheorems.LindebergFeller](CKMA/Probability/LimitTheorems/LindebergFeller.lean). Independent centered rows of square-integrable real variables with positive row variances. Feller infinitesimality is imposed only for the reverse implication.
- **06.36 Berry–Esseen bound** — proved; [CKMA.Probability.LimitTheorems.BerryEsseen](CKMA/Probability/LimitTheorems/BerryEsseen.lean). Kolmogorov distance of laws, positive variance and finite absolute third moment; explicit nonoptimal universal constant 100 (the proof, by Stein's method, gives 40).
- **06.51 Lévy–Khintchine formula** — proved; [CKMA.Probability.InfinitelyDivisible](CKMA/Probability/InfinitelyDivisible.lean). Probability convolution roots and actual Levy triplets with no atom at zero. The compensated exponent uses truncation x*1_{|x|<=1}, which fixes uniqueness.
- **06.60 Cramér's theorem** — proved; [CKMA.Probability.LargeDeviations.Cramer](CKMA/Probability/LargeDeviations/Cramer.lean). IID real variables with exponential moments near zero; TauCeti good-rate and LDP predicates at speed n+1. The rate is the Legendre transform of the extended-log MGF, retaining infinite exponential moments.
- **06.61 Sanov's theorem** — proved; [CKMA.Probability.LargeDeviations.Sanov](CKMA/Probability/LargeDeviations/Sanov.lean). Polish state spaces with the weak topology on probability measures. Both large deviation bounds at speed n+1 are proved, and Mathlib relative entropy is a good rate function.
- **06.62 Varadhan's integral lemma** — proved; [CKMA.Probability.LargeDeviations.Varadhan](CKMA/Probability/LargeDeviations/Varadhan.lean). Full open-lower/closed-upper LDP at speed n+1 and bounded continuous test functions, without goodness of the rate. Zero probabilities and infinite rates use extended logarithms and suprema.
- **07.4 Bernstein's inequality** — proved; [CKMA.Probability.Concentration.Bernstein](CKMA/Probability/Concentration/Bernstein.lean).
- **07.6 Equivalent sub-Gaussian descriptions** — proved; [CKMA.Probability.Concentration.Basic](CKMA/Probability/Concentration/Basic.lean). Concrete extended ψ₂ gauge, attained at its infimum, and quantitative scale implications among the tail, moment, ψ₂ and Mathlib sub-Gaussian MGF descriptions.
- **07.17 Gaussian logarithmic Sobolev inequality** — proved; [CKMA.Probability.GaussianLogSobolev](CKMA/Probability/GaussianLogSobolev.lean). Smooth real functions in Gaussian L2 on arbitrary finite-dimensional real Hilbert spaces; normalized KL-integrand entropy retains infinite entropy and has the exact factor two.
- **07.33 Symmetrization** — proved; [CKMA.Probability.Symmetrization](CKMA/Probability/Symmetrization.lean). Arbitrary nonempty classes of measurable functions with an integrable envelope, assuming measurability of the centered, ghost and signed suprema on the sample spaces; countable classes need no supremum-measurability hypothesis. Signs on an independent product factor.
- **07.43 Hanson–Wright inequality** — proved; [CKMA.Probability.HansonWright](CKMA/Probability/HansonWright.lean). A constant uniform over dimensions, probability spaces, coordinate laws and real matrices; concrete Euclidean operator and Frobenius norms. No symmetry restriction on the real matrix is needed.
- **07.47 Johnson–Lindenstrauss lemma** — proved; [CKMA.Probability.Concentration.JohnsonLindenstrauss](CKMA/Probability/Concentration/JohnsonLindenstrauss.lean). Uses log(2 max(N,1)) to include the empty configuration.
- **08.1 Brownian construction and continuous modification** — proved; [CKMA.Probability.BrownianTheory](CKMA/Probability/BrownianTheory.lean). Canonical probability law on the Borel space of continuous real paths; continuous modifications of pre-Brownian processes on their original probability space and every positive local Holder exponent below one half.
- **08.3 Strong Markov property** — proved; [CKMA.Probability.BrownianTheory](CKMA/Probability/BrownianTheory.lean). Finite-valued stopping times of the raw natural filtration, and almost surely finite stopping times of its right-continuous augmentation by ambient-measurable null sets (the usual augmentation for a complete measure). The post-stopping process is Brownian and its whole path is independent of the stopping-time sigma-algebra.
- **08.4 Reflection principle** — proved; [CKMA.Probability.BrownianTheory.Reflection.Bound](CKMA/Probability/BrownianTheory/Reflection/Bound.lean). Strictly positive barrier, nonnegative observation time including zero, and a path-supremum event expressed by existence of a hitting time.
- **08.7 Quadratic variation** — proved; [CKMA.Probability.BrownianQuadraticVariation](CKMA/Probability/BrownianQuadraticVariation.lean). Completed-interval sums: scalar and cross-coordinate UCP convergence, almost-sure convergence along summable-mesh partitions, and a bracket process characterized by UCP convergence along every vanishing-mesh sequence, unique up to modification, with bracket δᵢⱼ t for independent coordinates.
- **09.21 Young's integration theorem** — proved; [CKMA.Analysis.RoughPath.Sewing](CKMA/Analysis/RoughPath/Sewing.lean). Operator-valued integrands, normed-space integrators and Banach-valued outputs on a finite interval. The Hölder criterion and the complementary finite p,q-variation criterion are proved, including all-partition convergence and the Young–Loeve remainder. The sewing primitive is normalized and defined only on its interval.
- **09.22 Sewing lemma** — proved; [CKMA.Analysis.RoughPath.Sewing](CKMA/Analysis/RoughPath/Sewing.lean). Continuous increment fields with defect exponent greater than one, which forces vanishing on the diagonal; a unique normalized continuous interval primitive and convergence along arbitrary ordered partitions, including degenerate intervals.
- **10.5 Birkhoff pointwise theorem** — proved; [CKMA.Dynamics.Ergodic.Pointwise](CKMA/Dynamics/Ergodic/Pointwise.lean). Measure-preserving measurable systems and integrable real observables: the finite maximal ergodic inequality for any measure, the a.e. invariant-conditional-expectation limit on finite measure spaces, and the scalar-mean limit for ergodic probability systems. No standard-Borel restriction is needed here.
- **10.7 Kingman's subadditive theorem** — proved; [CKMA.Dynamics.Ergodic.Pointwise](CKMA/Dynamics/Ergodic/Pointwise.lean). Integrable positive-length subadditive real processes with a uniform lower bound on mean rates; invariant integrable limit, a.e. and L1 convergence, expectation-infimum formula, and ergodic constant limit.
- **10.9 Rokhlin tower lemma** — proved; [CKMA.Dynamics.Ergodic.Recurrence](CKMA/Dynamics/Ergodic/Recurrence.lean). Positive finite heights in an aperiodic standard-Borel probability system, with a bimeasurable measure-preserving automorphism; pairwise disjoint image levels and near-full union mass.
- **10.48 Furstenberg multiple recurrence** — partial; [CKMA.Dynamics.Ergodic.Recurrence](CKMA/Dynamics/Ergodic/Recurrence.lean). The interval Varnavides count follows from existence of one progression in every dense subset at a fixed finite scale. The positive-liminf ergodic conclusion inherits the finite progression gap at lengths at least four.
- **11.9 Newton and Maclaurin inequalities** — proved; [CKMA.Analysis.Inequalities.NewtonMaclaurin](CKMA/Analysis/Inequalities/NewtonMaclaurin.lean). Finite real tuples and normalized Mathlib multiset elementary symmetric polynomials: Newton log-concavity for arbitrary real entries and every k ≥ 1, and the full Maclaurin root chain for nonnegative entries, zeros allowed.
- **11.22 Hardy–Littlewood–Pólya characterization** — proved; [CKMA.Analysis.Convex.Majorization](CKMA/Analysis/Convex/Majorization.lean).
- **11.24 Karamata's inequality** — proved; [CKMA.Analysis.Convex.Majorization](CKMA/Analysis/Convex/Majorization.lean).
- **11.32 Discrete Hardy inequality** — proved; [CKMA.Analysis.Inequalities.Hardy](CKMA/Analysis/Inequalities/Hardy.lean). Extended nonnegative sums for arbitrary nonnegative sequences; sharpness already on finitely supported inputs, for every real exponent p>1.
- **11.37 Hilbert's integral inequality** — proved; [CKMA.Analysis.Inequalities.Hilbert](CKMA/Analysis/Inequalities/Hilbert.lean). Integral and discrete upper bounds with the constant π/sin(π/p), and its optimality: it is the least admissible constant in both forms.
- **11.38 Carleman's inequality** — proved; [CKMA.Analysis.Inequalities.Carleman](CKMA/Analysis/Inequalities/Carleman.lean). Nonnegative summable sequences; the constant e is optimal already for finitely supported sequences.
- **12.9 Choquet representation** — proved; [CKMA.Analysis.Convex.Duality.Choquet](CKMA/Analysis/Convex/Duality/Choquet.lean). Compact metrizable convex subsets of locally convex Hausdorff real spaces; probability on the subset, carried by its extreme points, tested by continuous affine maps.
- **12.21 Subdifferential sum rule** — proved; [CKMA.Analysis.Convex.Duality](CKMA/Analysis/Convex/Duality.lean). The normed-space sum rule for proper convex functions under a common finite-domain continuity qualification, and the finite-dimensional sum rule when the relative interiors of the domains meet; neither completeness nor lower semicontinuity is assumed.
- **12.32 Everywhere-defined proximal mapping** — proved; [CKMA.Analysis.Convex.Proximal](CKMA/Analysis/Convex/Proximal.lean). Proper lower semicontinuous convex extended-real functions on real Hilbert spaces: proximal existence and uniqueness, subdifferential characterization, firm nonexpansiveness and a guarded totalized proximal map.
- **12.39 Fenchel–Rockafellar duality** — proved; [CKMA.Analysis.Convex.Duality.FenchelRockafellar](CKMA/Analysis/Convex/Duality/FenchelRockafellar.lean). Proper convex functions on real normed spaces and a bounded linear map, with a common finite point where g is continuous and a primal value above −∞; equality and dual attainment, without primal attainment. Neither completeness nor lower semicontinuity is assumed.
- **12.40 Slater and KKT conditions** — proved; [CKMA.Analysis.Convex.Duality.KKT](CKMA/Analysis/Convex/Duality/KKT.lean). Finite-dimensional Slater/KKT necessity, and sufficiency in arbitrary real normed spaces; explicit subgradient and complementary-slackness data, including empty finite constraint lists.
- **12.45 Ekeland variational principle** — proved; [CKMA.Analysis.Convex.Ekeland](CKMA/Analysis/Convex/Ekeland.lean). Extended-real proper l.s.c. bounded-below functions on complete metric spaces; positive error epsilon and distance scale, finite initial value. Epsilon positivity is essential for the strict variational inequality.
- **12.50 Clarke gradient representation** — proved; [CKMA.Analysis.Convex.Clarke](CKMA/Analysis/Convex/Clarke.lean). The support identity is proved for a locally Lipschitz function on any real normed space. In finite dimensions, under Lipschitz control on one ball, the generalized gradient is nonempty, compact, and convex, and equals the closed convex hull of reachable derivatives.
- **13.7 Cauchy interlacing** — proved; [CKMA.Analysis.InnerProductSpace.MatrixInequalities](CKMA/Analysis/InnerProductSpace/MatrixInequalities.lean). Real or complex finite-dimensional Hilbert endomorphisms. Compression is supplied by a linear isometry; symmetry of the compression is derived internally.
- **13.8 Weyl inequalities** — proved; [CKMA.Analysis.InnerProductSpace.MatrixInequalities](CKMA/Analysis/InnerProductSpace/MatrixInequalities.lean). Real or complex Hermitian endomorphisms with zero-based sorted indices. Symmetry of the sum follows from the two summands.
- **13.10 Hoffman–Wielandt inequality** — proved; [CKMA.Analysis.InnerProductSpace.MatrixInequalities](CKMA/Analysis/InnerProductSpace/MatrixInequalities.lean). Real or complex operators with supplied orthonormal eigenbases; unconditional normal eigenbasis existence is a complex-space fact supplied by TauCeti.
- **13.13 Von Neumann trace inequality** — proved; [CKMA.Analysis.InnerProductSpace.MatrixInequalities](CKMA/Analysis/InnerProductSpace/MatrixInequalities.lean). Linear maps between finite-dimensional real or complex inner-product spaces, with singular values in decreasing order summed over the source dimension.
- **13.18 Eckart–Young–Mirsky theorem** — proved; [CKMA.Analysis.InnerProductSpace.MatrixInequalities](CKMA/Analysis/InnerProductSpace/MatrixInequalities.lean). SVD truncation of rank at most k is minimal for every unitarily invariant seminorm. The operator-norm error equals the singular value of index k, and the squared Frobenius error is the tail of squares from that index.
- **14.40 Nash inequality** — proved; [CKMA.Analysis.Sobolev.Nash](CKMA/Analysis/Sobolev/Nash.lean). Real scalar L1 ∩ H1 with a supplied weak Frechet derivative; positive dimension.
- **15.28 Eberlein–Šmulian theorem** — proved; [CKMA.Analysis.FunctionalAnalysis.WeakCompactness](CKMA/Analysis/FunctionalAnalysis/WeakCompactness.lean). Real or complex normed spaces, without a completeness assumption; relative compactness is closure-compactness in the actual weak topology, and subsequence limits are allowed in the ambient space.
- **15.29 James compactness theorem, sufficiency** — proved; [CKMA.Analysis.FunctionalAnalysis.WeakCompactness.James](CKMA/Analysis/FunctionalAnalysis/WeakCompactness/James.lean). A norm-closed convex set in a real Banach space is weakly compact if each continuous linear functional attains its supremum. Attainment gives nonemptiness and boundedness.
- **15.33 Uniform convexity of $L^p$ away from the Hilbert case** — proved; [CKMA.Analysis.FunctionalAnalysis.WeakCompactness](CKMA/Analysis/FunctionalAnalysis/WeakCompactness.lean). Mathlib UniformConvexSpace for scalar Lp over any measure, real or complex scalars, 1<p<infinity. The Hilbert exponent is included in the general interface.
- **16.13 Bipolar theorem for dual pairs** — proved; [CKMA.Analysis.LocallyConvex.Bipolar](CKMA/Analysis/LocallyConvex/Bipolar.lean). In fact no separating hypothesis is needed when the closure is explicitly in WeakBilin B.
- **17.21 Rosenthal $\ell^1$ theorem** — partial; [CKMA.Analysis.BanachSpace.Rosenthal](CKMA/Analysis/BanachSpace/Rosenthal.lean). Every bounded sequence in a real normed space has a weakly Cauchy subsequence or a subsequence satisfying two-sided finite-coefficient ℓ¹ estimates. The complex version and a bundled span equivalence remain.
- **17.23 Dunford–Pettis compactness in $L^1$** — proved; [CKMA.Analysis.FunctionalAnalysis.WeakCompactness](CKMA/Analysis/FunctionalAnalysis/WeakCompactness.lean). Finite measure spaces and real/complex scalar L1; reuses Mathlib UniformIntegrable, whose predicate already includes uniform L1 boundedness.
- **17.38 Kwapień theorem** — partial; [CKMA.Analysis.BanachSpace.Geometry](CKMA/Analysis/BanachSpace/Geometry.lean). The Rademacher type-two and cotype-two characterization of real Banach spaces is proved in both directions. The implication from Hilbertizability also holds in real normed spaces.
- **17.39 Dvoretzky theorem** — partial; [CKMA.Analysis.BanachSpace.Dvoretzky](CKMA/Analysis/BanachSpace/Dvoretzky.lean). For every finite Euclidean dimension and each positive distortion tolerance, a real infinite-dimensional normed space contains a scaled embedding with distortion at most 1+epsilon. The complex version and the explicit Banach–Mazur formulation remain.
- **17.46 Superreflexive renorming theorem** — partial; [CKMA.Analysis.BanachSpace.Renorming](CKMA/Analysis/BanachSpace/Renorming.lean). For real Banach spaces, superreflexivity is equivalent to admitting an equivalent uniformly convex seminorm and to admitting an equivalent uniformly smooth seminorm. Both equivalences are proved. Complex analogues remain.
- **17.54 Pietsch domination theorem** — proved; [CKMA.Analysis.BanachSpace.Pietsch](CKMA/Analysis/BanachSpace/Pietsch.lean). For real and complex operators and every finite p ≥ 1, the summing norm bound is equivalent to domination with the same constant by a Borel inner-regular probability on the weak-star dual unit ball. A finite summing norm is the attained optimal constant.
- **17.57 Grothendieck inequality** — partial; [CKMA.Analysis.BanachSpace.Geometry](CKMA/Analysis/BanachSpace/Geometry.lean). The real scalar-field inequality is proved with constant 8 for finite matrices and finite-dimensional Euclidean vectors. Arbitrary finite Hilbert families reduce to their span. The complex scalar version remains.
- **19.5 Band projections** — proved; [CKMA.Analysis.OrderedSpace.Bands](CKMA/Analysis/OrderedSpace/Bands.lean). An algebraic real Riesz space with Dedekind completeness on the chosen order; range, disjoint-complement kernel, idempotence, positivity, domination by identity, and positive-vector supremum characterization.
- **19.8 Freudenthal spectral theorem** — partial; [CKMA.Analysis.OrderedSpace.Bands.Freudenthal](CKMA/Analysis/OrderedSpace/Bands/Freudenthal.lean). The order-error approximation |x − Σ aᵢvᵢ| ≤ ε·u, by pairwise disjoint components of u ≥ 0 for x in the principal order ideal of u, is proved for real Riesz spaces with principal band projections. The order-unit gauge API and an abstract order-unit normed-space packaging remain.
- **19.20 Riesz–Kantorovich theorem** — partial; [CKMA.Analysis.OrderedSpace.Bands](CKMA/Analysis/OrderedSpace/Bands.lean). The equivalence of order-bounded and regular operators into a Dedekind-complete real Riesz space is proved, as is the binary supremum and its Riesz–Kantorovich formula. Bundling the full Dedekind-complete operator lattice and the operator-modulus formula remain.
- **19.27 Kakutani representation of AM spaces with unit** — partial; [CKMA.Analysis.OrderedSpace.Representation.AM.Norm](CKMA/Analysis/OrderedSpace/Representation/AM/Norm.lean). AM Banach lattice with a unit represented by a lattice isometric linear equivalence to real C(K), taking the unit to one; K may be empty for the zero space. The C(K)-is-AM converse is not separately stated.
- **19.29 Kakutani representation of AL spaces** — partial; [CKMA.Analysis.OrderedSpace.Representation](CKMA/Analysis/OrderedSpace/Representation.lean). Real AL Banach lattice representation as a lattice-isometric L1 space and the KB consequence. The representing measure is not restricted to sigma-finite measures. Full net-based order continuity remains.
- **20.19 Gleason–Kahane–Żelazko theorem** — proved; [CKMA.Analysis.BanachAlgebra.GleasonKahaneZelazko](CKMA/Analysis/BanachAlgebra/GleasonKahaneZelazko.lean). Unital complex Banach algebras; algebraic normalized functional, no continuity or commutativity assumed.
- **20.23 Shilov boundary theorem** — proved; [CKMA.Analysis.BanachAlgebra.ShilovBoundary](CKMA/Analysis/BanachAlgebra/ShilovBoundary.lean). Point-separating subalgebra of C(K, ℂ), not necessarily closed, on compact K (separation forces Hausdorff); smallest closed norming boundary. The convention sSup ∅ = 0 includes empty K.
- **20.40 Wiener lemma** — proved; [CKMA.Analysis.BanachAlgebra.Wiener](CKMA/Analysis/BanachAlgebra/Wiener.lean).
- **20.41 Wiener Tauberian theorem** — partial; [CKMA.Analysis.BanachAlgebra.WienerTauberian](CKMA/Analysis/BanachAlgebra/WienerTauberian.lean). Density of the translates of a complex-valued L1 function on the real line is equivalent to nonvanishing of its Fourier transform. The convolution-ideal and general LCA formulations remain.
- **20.47 Cohen–Hewitt factorization** — partial; [CKMA.Analysis.BanachAlgebra.CohenHewitt](CKMA/Analysis/BanachAlgebra/CohenHewitt.lean). Possibly nonunital real or complex Banach algebras with a bounded directed left approximate identity acting strongly on the module. The factorization x = ay is proved, with ‖a‖ ≤ M and ‖y − x‖ < ε in the companion form. The essential-module characterization and y ∈ closure(Ax) remain.
- **21.11 Atkinson theorem** — upstream; TauCeti `TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one`. TauCeti's Atkinson theorem: an operator between Banach spaces over a complete RCLike-type field (ℝ or ℂ) is Fredholm exactly when it is invertible modulo compact operators on both sides; no quotient Calkin algebra is introduced.
- **21.15 Analytic Fredholm theorem** — partial; [CKMA.Analysis.Operator.AnalyticFredholm.Reduction](CKMA/Analysis/Operator/AnalyticFredholm/Reduction.lean). Invertibility at one point gives isolated exceptional parameters, analytic inverse elsewhere and genuine positive-order inverse poles with nonzero analytic regularizations. Finite-rank principal parts remain.
- **21.16 Discrete spectrum of self-adjoint operators** — proved; [CKMA.Analysis.Operator.Fredholm](CKMA/Analysis/Operator/Fredholm.lean). The essential spectrum is the Fredholm essential spectrum. Compact-perturbation invariance and the characterization by isolated eigenvalues of finite multiplicity are proved.
- **21.22 Schatten Hölder inequality** — partial; [CKMA.Analysis.Operator.TraceIdeals](CKMA/Analysis/Operator/TraceIdeals.lean). Sharp constant-one bound for finite real exponents p,q,r ≥ 1, using the TauCeti Schatten gauges on arbitrary Hilbert spaces. The infinite-exponent endpoints remain.
- **21.23 Trace and cyclicity** — proved; [CKMA.Analysis.Operator.TraceIdeals](CKMA/Analysis/Operator/TraceIdeals.lean). Absolute convergence, basis independence, trace-norm bound and bounded-product cyclicity, with the actual upstream Schatten-one gauge.
- **21.26 Wold decomposition** — proved; [CKMA.Analysis.Operator.Dilation](CKMA/Analysis/Operator/Dilation.lean). Isometries on real or complex Hilbert spaces; wandering coefficient space ker(V*), invariant-surjective unitary part, pairwise orthogonal forward wandering spaces and unconditional decompositions.
- **21.30 Unitary dilation theorem** — proved; [CKMA.Analysis.Operator.Dilation](CKMA/Analysis/Operator/Dilation.lean). Minimal unitary power dilation and unique intertwining isometry for contractions; larger representation space bundled as ComplexHilbertSpace.
- **21.37 Commutant lifting** — proved; [CKMA.Analysis.Operator.Dilation](CKMA/Analysis/Operator/Dilation.lean). Existence of the minimal co-invariant isometric dilation, and the norm-preserving commuting coextension for every co-invariant isometric dilation, expressed with actual adjoints and operator norms.
- **22.19 First representation theorem** — proved; [CKMA.Analysis.Operator.ClosedForms](CKMA/Analysis/Operator/ClosedForms.lean). Densely defined real or complex Hermitian sesquilinear form with an explicit real lower bound; completeness is in its form graph norm, not the ambient Hilbert norm. Unique self-adjoint representing partial map with matching lower bound.
- **22.21 Friedrichs extension** — partial; [CKMA.Analysis.Operator.ClosedForms](CKMA/Analysis/Operator/ClosedForms.lean). Friedrichs existence/lower-bound clause for a densely defined semibounded symmetric operator; the canonical form completion and uniqueness characterization remain.
- **22.22 KLMN theorem** — proved; [CKMA.Analysis.Operator.ClosedForms](CKMA/Analysis/Operator/ClosedForms.lean). Symmetric relative-form perturbation of a closed form with any real lower bound -c₀, relative bound 0 ≤ a < 1 and any real constant c; same domain and explicit lower bound -((1 - a)c₀ + c).
- **22.32 Kato–Rellich theorem: cores** — proved; [CKMA.Analysis.Operator.KatoRellich](CKMA/Analysis/Operator/KatoRellich.lean). Every core of a self-adjoint operator remains a core of a symmetric relatively bounded perturbation with relative bound strictly less than one, and restriction to that core is essentially self-adjoint.
- **22.34 Analytic isolated eigenvalues** — partial; [CKMA.Analysis.Operator.AnalyticFredholm](CKMA/Analysis/Operator/AnalyticFredholm.lean). Bounded type-(A) families near zero, algebraically simple eigenpair specified by a rank-one reduced resolvent; actual holomorphic eigenvalue and eigenvector branches. Finite clusters, Riesz projections and unbounded type-(A)/(B) families remain.
- **22.38 Birman–Schwinger principle** — partial; [CKMA.Analysis.Operator.SpectralDynamics](CKMA/Analysis/Operator/SpectralDynamics.lean). Bounded-operator kernel equivalence for a free operator with nonnegative quadratic form and positive shift; the factor need not be compact or self-adjoint. The unbounded form setting and eigenvalue counting statements remain.
- **22.63 RAGE theorem** — partial; [CKMA.Analysis.Operator.SpectralDynamics](CKMA/Analysis/Operator/SpectralDynamics.lean). Bounded self-adjoint generators: continuous-subspace compact-observation time averages and pure-point relative compactness of full unitary orbits. Unbounded generators remain.
- **23.9 GNS cyclic vector and uniqueness** — partial; [CKMA.Analysis.CStarAlgebra.Representation](CKMA/Analysis/CStarAlgebra/Representation.lean). Uniqueness of cyclic realizations, including nonunital representations. Existence of the nonunital cyclic vector remains.
- **23.10 Gelfand–Naimark theorem** — partial; [CKMA.Analysis.CStarAlgebra.Representation](CKMA/Analysis/CStarAlgebra/Representation.lean). An isometric representation with closed range, on a Hilbert space in the algebra's universe, is proved for every C*-algebra, including a nonunital one, from TauCeti's faithful nondegenerate representation. Faithfulness of the direct sum of the state GNS representations is not stated and remains.
- **23.21 Bicommutant theorem** — statement; [CKMA.Analysis.CStarAlgebra.OperatorClosures.Bicommutant](CKMA/Analysis/CStarAlgebra/OperatorClosures/Bicommutant.lean). Unital star subalgebra, with explicit finite-vector and finite-matrix-coefficient neighborhood definitions of the strong and weak operator closures.
- **23.22 Kaplansky density theorem** — partial; [CKMA.Analysis.CStarAlgebra.OperatorClosures.Kaplansky](CKMA/Analysis/CStarAlgebra/OperatorClosures/Kaplansky.lean). Possibly nonunital star algebra, not necessarily norm-closed, acting nondegenerately; general and self-adjoint unit-ball strong density. Positive unit-ball version remains.
- **23.65 Free central limit theorem** — proved; [CKMA.Probability.FreeProbability](CKMA/Probability/FreeProbability.lean). Linear functional with value one at the unit and identically distributed free centered variance-one variables; neither positivity of the functional nor self-adjointness of the variables is assumed. Convergence of all normalized-sum moments to explicit semicircle (Catalan) moments.
- **23.68 R-transform linearization** — proved; [CKMA.Probability.FreeProbability](CKMA/Probability/FreeProbability.lean). Concrete triangular cumulant recursion, coefficient additivity for free variables, and R-transform series convergence/additivity on a common disk for bounded variables and a bounded normalized functional.
- **24.13 Variation of constants** — statement; [CKMA.Analysis.Semigroup.Inhomogeneous.Classical](CKMA/Analysis/Semigroup/Inhomogeneous/Classical.lean). Uses pinned TauCeti C0 semigroups and generators; unique continuous integrated solution for L1 forcing and classical interior-time regularity for C1 forcing/domain initial data.
- **24.17 Trotter–Kato approximation** — proved; [CKMA.Analysis.Semigroup.TrotterKato](CKMA/Analysis/Semigroup/TrotterKato.lean). One sufficiently large real resolvent parameter and a common exponential bound; equivalent uniform-on-bounded-time strong convergence.
- **24.18 Chernoff product formula** — proved; [CKMA.Analysis.Semigroup.Approximation](CKMA/Analysis/Semigroup/Approximation.lean). Product family with F 0 = 1 and stability bound, no continuity in t assumed, with tangency on an actual generator core; uniform convergence on bounded nonnegative time intervals.
- **24.20 Analytic generation theorem** — proved; [CKMA.Analysis.Semigroup.Sectorial](CKMA/Analysis/Semigroup/Sectorial.lean). Equivalence between sectoriality of the negative generator with angle below π/2 and a bounded holomorphic extension of the semigroup on a positive sector. The two directions give resolvent bounds and construct an extension by a Dunford integral.
- **24.23 Balakrishnan formula** — partial; [CKMA.Analysis.Semigroup.Sectorial](CKMA/Analysis/Semigroup/Sectorial.lean). The normalized resolvent integral on D(B) is integrable and defines a closable operator with a closed fractional-power graph. A full fractional-power and domain calculus remains.
- **24.35 Analytic spectral mapping** — proved; [CKMA.Analysis.Semigroup.Sectorial](CKMA/Analysis/Semigroup/Sectorial.lean). Complex semigroups with a holomorphic sectorial extension or eventual operator-norm continuity. The formula holds at every positive time and excludes zero from the time-operator spectrum.
- **24.39 Gearhart–Prüss theorem** — proved; [CKMA.Analysis.Semigroup.Stability](CKMA/Analysis/Semigroup/Stability.lean). Bounded C0 semigroups on complex Hilbert spaces and the uniform imaginary-axis generator resolvent criterion.
- **24.40 Arendt–Batty–Lyubich–Vũ theorem** — partial; [CKMA.Analysis.Semigroup.Stability](CKMA/Analysis/Semigroup/Stability.lean). Strong stability is proved for bounded semigroups on reflexive complex normed spaces with countable imaginary-axis generator spectrum and no generator eigenvalues there. Reflexivity gives completeness. The general Banach-adjoint criterion remains.
- **24.52 Crandall–Liggett generation** — proved; [CKMA.Analysis.Semigroup.Accretive](CKMA/Analysis/Semigroup/Accretive.lean). Concrete multivalued m-accretive graph and guarded resolvent; nonlinear contraction semigroup on the domain closure, continuous in time, with Euler convergence uniform on bounded time intervals at every point of the domain closure.
- **25.3 Hilbert–Schmidt kernels** — proved; [CKMA.Analysis.IntegralEquation.HilbertSchmidt](CKMA/Analysis/IntegralEquation/HilbertSchmidt.lean). Real or complex scalars. Sigma-finite measures with a supplied Hilbert basis; exact Hilbert-Schmidt energy and scalar-star adjoint kernel.
- **25.8 Mercer theorem** — proved; [CKMA.Analysis.IntegralEquation.Mercer](CKMA/Analysis/IntegralEquation/Mercer.lean). Continuous positive-semidefinite kernel on compact Hausdorff D with finite full-support Borel measure; trace-class kernel operator, nonnegative eigenvalues, continuous normalized eigenfunctions, unconditional expansion and uniform absolute tails, including finite-rank/zero kernels.
- **25.18 Volterra solvability** — partial; [CKMA.Analysis.IntegralEquation.Volterra](CKMA/Analysis/IntegralEquation/Volterra.lean). Existence and uniqueness for continuous triangular kernels are proved. Successive-substitution convergence and continuous data dependence remain.
- **25.23 Abel inversion** — proved; [CKMA.Analysis.IntegralEquation.FractionalIntegral](CKMA/Analysis/IntegralEquation/FractionalIntegral.lean). Real integrable functions on a bounded interval (0,T). The semigroup law, the range characterization, and differentiation inversion hold almost everywhere. Vanishing at zero is the value of the absolutely continuous representative.
- **25.47 Collectively compact approximation theorem** — proved; [CKMA.Analysis.IntegralEquation.CollectiveCompactness](CKMA/Analysis/IntegralEquation/CollectiveCompactness.lean). Strong collectively compact approximation on a real or complex Banach space.
- **26.16 Failure of the critical $L^\infty$ embedding** — statement; [CKMA.Analysis.Sobolev.Critical.Integrability](CKMA/Analysis/Sobolev/Critical/Integrability.lean). Any nonempty open Euclidean domain, dimension at least two; essential unboundedness is stated by failure of MemLp at infinity.
- **26.31 Quasicontinuity** — proved; [CKMA.Analysis.Sobolev.CapacityAndBBM](CKMA/Analysis/Sobolev/CapacityAndBBM.lean). Inhomogeneous C1,p capacity from smooth compact tests and open outer approximation; real weak first-order functions with finite p>1, including quasi-everywhere uniqueness.
- **26.37 Fractional Hilbert identity** — statement; [CKMA.Analysis.Sobolev.Fractional](CKMA/Analysis/Sobolev/Fractional.lean). Extended square energies and their quantitative comparison, on L2; bundling the two Sobolev spaces is separate infrastructure.
- **26.42 Bourgain–Brezis–Mironescu limit** — proved; [CKMA.Analysis.Sobolev.CapacityAndBBM.BBM](CKMA/Analysis/Sobolev/CapacityAndBBM/BBM.lean). Real scalar W¹,ᵖ functions on Euclidean space for every finite p ≥ 1. The exact constant is a unit-ball moment, equivalent to the sphere constant by radial integration.
- **26.53 Real interpolation theorem** — partial; [CKMA.Analysis.Interpolation.Bounds](CKMA/Analysis/Interpolation/Bounds.lean). The exact K-method bound M₀^(1−θ)M₁^θ, with M₀, M₁ ≥ 0, 0 ≤ θ ≤ 1 and any exponent including infinity, for TauCeti compatible couples of normed spaces on elements of finite K-norm; also as the operator bound on TauCeti's bundled interpolation spaces (Banach when the endpoints are) for q ≥ 1.
- **26.54 Complex interpolation theorem** — upstream; TauCeti `TauCeti.CompatibleCouple.ComplexMethodSpace.norm_map_le`. TauCeti's exact Calderón bound ‖Tu‖_θ ≤ M₀^(1−θ)M₁^θ‖u‖_θ on the bundled normed space [X₀, X₁]_θ (Banach when X₀, X₁ are), for complex normed compatible couples in a T1 ambient space, endpoint maps agreeing on X₀ ∩ X₁, M₀, M₁ ≥ 0 and 0 ≤ θ ≤ 1.
- **27.4 Hausdorff–Young inequality** — partial; [CKMA.Analysis.Fourier.HausdorffYoung](CKMA/Analysis/Fourier/HausdorffYoung.lean). The inequality is proved for integrable functions on finite-dimensional real inner product spaces, and failure above p = 2 is proved for Schwartz functions. Extension to a bounded Fourier map on all of Lp remains.
- **27.13 Heisenberg uncertainty** — partial; [CKMA.Analysis.Fourier.Inequalities](CKMA/Analysis/Fourier/Inequalities.lean). Uncentered coordinate inequality with explicit L2 moment assumptions; centered versions and Gaussian equality classification remain.
- **27.17 Fejér summation** — partial; [CKMA.Analysis.Fourier.CircleConvergence](CKMA/Analysis/Fourier/CircleConvergence.lean). One-dimensional probability circle: finite-p convergence, uniform convergence for continuous functions, and every lifted Lebesgue point. The product-kernel multidimensional interface remains.
- **27.22 Carleson–Hunt theorem** — statement; [CKMA.Analysis.Fourier.CircleSummation](CKMA/Analysis/Fourier/CircleSummation.lean). Actual symmetric Fourier sums using Mathlib coefficients and circle characters; extended maximal pth-moment bound and almost-everywhere Fourier convergence for every 1<p<infinity.
- **27.35 Hilbert transform as a principal-value integral** — proved; [CKMA.Analysis.Fourier.HilbertTransform](CKMA/Analysis/Fourier/HilbertTransform.lean). Almost-everywhere convergence for every 1 ≤ p < ∞, identification on L² with the one-dimensional Riesz Fourier multiplier, and the weak (1,1) bound for all integrable data.
- **27.44 Weighted maximal theorem** — statement; [CKMA.Analysis.Fourier.WeightedMaximal](CKMA/Analysis/Fourier/WeightedMaximal.lean). Ball-based A_p and A_1 characteristics, positive locally integrable weights, weighted Haar densities, and TauCeti centered maximal function. Ball/cube classes are mathematically equivalent, but an explicit cube-comparison adapter remains.
- **28.2 The modular homomorphism** — upstream; TauCeti `TauCeti.continuous_modularCharacter`, `MeasureTheory.Measure.inv_eq_withDensity_modularCharacter_of_regular`. TauCeti's theorems: Mathlib's modular character, the reciprocal of Δ_G, is continuous on every locally compact group; for a regular Haar measure, μ.inv = μ.withDensity(modularCharacter), with no σ-finiteness. TauCeti also gives the inversion formulas for Bochner and lower integrals.
- **28.24 Pontryagin duality** — statement; [CKMA.Analysis.Fourier.LocallyCompactAbelian](CKMA/Analysis/Fourier/LocallyCompactAbelian.lean). General locally compact Hausdorff abelian groups; evaluation formula specifies the topological double-dual equivalence using Mathlib compact-open duals.
- **28.29 Plancherel theorem** — partial; [CKMA.Analysis.Fourier.LocallyCompactAbelian](CKMA/Analysis/Fourier/LocallyCompactAbelian.lean). Second-countable LCA groups, normalized dual Haar measure, a Plancherel isometry equivalence with the L1 Fourier integral on L1∩L2, and Hausdorff-Young bounds on L1∩Lp. General non-sigma-compact groups and bundled all-Lp extensions remain.
- **28.58 Amenability and invariant means** — partial; [CKMA.Analysis.Fourier.InvariantMean](CKMA/Analysis/Fourier/InvariantMean.lean). The invariant-mean formulation agrees with TauCeti amenability for regular Haar measures. Compact and abelian groups admit Haar invariant means, and every closed subgroup of an amenable locally compact group is amenable.
- **29.2 Frame operator criterion** — partial; [CKMA.Analysis.InnerProductSpace.Frame](CKMA/Analysis/InnerProductSpace/Frame.lean). Concrete coefficient energies, Bessel/frame predicates, analysis criterion and synthesis-surjectivity criterion. The explicit operator-order equivalence remains.
- **29.3 Canonical dual reconstruction** — partial; [CKMA.Analysis.InnerProductSpace.Frame](CKMA/Analysis/InnerProductSpace/Frame.lean). Reciprocal reversed bounds and both unconditional expansions; optimality of those bounds is not stated.
- **29.46 Density obstruction** — partial; [CKMA.Analysis.Fourier.Gabor](CKMA/Analysis/Fourier/Gabor.lean). Rectangular one-dimensional single-window Gabor families: frame and Riesz-sequence density bounds and the critical-density basis corollary. Higher dimensions remain. The corollary inherits admitted dependencies.
- **29.51 Balian–Low theorem** — statement; [CKMA.Analysis.Fourier.Gabor](CKMA/Analysis/Fourier/Gabor.lean). L2 Gabor Riesz bases, concrete time-frequency translates, and the incompatibility of finite second moments on both the window and its L2 Fourier transform.
- **29.58 Shannon sampling theorem** — proved; [CKMA.Analysis.Fourier.Sampling](CKMA/Analysis/Fourier/Sampling.lean). Inverse-integral representatives formed by restricting arbitrary L2 frequency data to [-B,B], B>0, with normalized sinc. Outside-band data are irrelevant to these representative-only conclusions.
- **29.61 Kadec's one-quarter theorem** — proved; [CKMA.Analysis.Fourier.NonuniformSampling](CKMA/Analysis/Fourier/NonuniformSampling.lean). For each positive bandwidth the normalized exponentials form a Riesz basis when the uniform normalized displacement is below one quarter. For every larger threshold an outward perturbation has a nonzero orthogonal L² function.
- **29.62 Landau's necessary densities** — statement; [CKMA.Analysis.Fourier.NonuniformSampling](CKMA/Analysis/Fourier/NonuniformSampling.lean). Uniformly separated sample sets, extended lower/upper Beurling densities, and stable sampling/interpolation for inverse-integral bandlimited representatives.
- **29.68 Stable recovery from restricted isometry** — proved; [CKMA.Analysis.Approximation.CompressedSensing](CKMA/Analysis/Approximation/CompressedSensing.lean). For real or complex finite-coordinate signals, a restricted-isometry bound at order twice the positive sparsity, below sqrt(2)-1, yields dimension-independent basis-pursuit stability. The error is controlled by the best sparse ℓ¹ error and the nonnegative noise tolerance.
- **30.27 Calderón–Vaillancourt theorem** — partial; [CKMA.Analysis.Microlocal.Symbols](CKMA/Analysis/Microlocal/Symbols.lean). The finite-derivative L² estimate is proved for physical-convention left quantization on Schwartz inputs. A bundled extension to all L² inputs remains.
- **30.28 Sobolev mapping theorem** — partial; [CKMA.Analysis.Microlocal.Symbols](CKMA/Analysis/Microlocal/Symbols.lean). The global S1,0 Sobolev estimate for physical-convention left quantization is proved on Schwartz inputs via the TauCeti bounded Bessel-potential realization. Properly supported local variants remain.
- **30.31 Sharp Gårding inequality** — partial; [CKMA.Analysis.Microlocal.Symbols](CKMA/Analysis/Microlocal/Symbols.lean). Nonnegative symbols depending only on position or only on frequency have nonnegative quadratic forms with the stated left quantization. General mixed symbols and the sharp Sobolev loss remain.
- **31.17 Floquet theorem** — proved; [CKMA.Analysis.ODE.PeriodicAndSturm](CKMA/Analysis/ODE/PeriodicAndSturm.lean). Normalized fundamental operator curves for finite-dimensional real/complex spaces; complex period T and real period 2T factorizations with invertible C1 periodic factors.
- **31.20 Sturm separation and comparison** — proved; [CKMA.Analysis.ODE.PeriodicAndSturm](CKMA/Analysis/ODE/PeriodicAndSturm.lean). Classical regular interval equations with positive leading coefficient, positive weight for spectral comparison, consecutive lower-mode zeros, and a Wronskian independence test for separation.
- **31.24 Lyapunov's direct theorem** — partial; [CKMA.Dynamics.Lyapunov](CKMA/Dynamics/Lyapunov.lean). Local stability and attraction for an existing global flow. The strict criterion assumes continuity of the vector field. Local ODE construction, continuation and proper global variants remain.
- **31.26 LaSalle invariance principle** — proved; [CKMA.Dynamics.Lyapunov](CKMA/Dynamics/Lyapunov.lean). A compact positively invariant subset of an existing global flow, with no finite-rest-set assumption.
- **31.38 Poincaré–Bendixson theorem** — proved; [CKMA.Dynamics.ODE.Planar](CKMA/Dynamics/ODE/Planar.lean). Existing global C1 planar flow with an orbit in a compact forward absorbing set; no equilibrium in its omega-limit set, which is identified with a whole periodic orbit.
- **32.50 Wave Cauchy problem in energy spaces** — proved; [CKMA.Analysis.PDE.Wave](CKMA/Analysis/PDE/Wave.lean). Actual TauCeti W1,2 position states and L2 velocities, continuous on a compact time interval; positive wave speed, L1-in-time L2 forcing, integrated weak velocity equation, and unique time-interval curves.
- **32.52 Finite propagation speed** — proved; [CKMA.Analysis.PDE.Wave.Propagation](CKMA/Analysis/PDE/Wave/Propagation.lean). Two energy solutions whose initial positions agree a.e. on a ball, whose initial velocities agree there, and whose forcing agrees in the backward shrinking cone have agreeing position components, as TauCeti W1p values, a.e. on later shrinking balls.
- **33.9 Higher integrability of the gradient** — proved; [CKMA.Analysis.PDE.EllipticEstimates](CKMA/Analysis/PDE/EllipticEstimates.lean). Actual W1,2 weak gradients and bounded measurable uniformly elliptic divergence coefficients; homogeneous and divergence-forcing local Meyers estimate on concentric unit/two balls.
- **33.14 Alexandrov–Bakelman–Pucci estimate** — partial; [CKMA.Analysis.PDE.EllipticEstimates](CKMA/Analysis/PDE/EllipticEstimates.lean). The classical C2-in-domain, continuous-up-to-boundary ABP inequality on bounded domains with extended source norm is proved. The W2,n strong-solution interface remains.
- **33.15 Krylov–Safonov theorem** — partial; [CKMA.Analysis.PDE.EllipticEstimates](CKMA/Analysis/PDE/EllipticEstimates.lean). Uniform Harnack and interior Hölder estimates for classical C² solutions of a pointwise uniformly elliptic equation. Measurability of the coefficient is not required. The general strong-solution formulation remains.
- **33.16 Interior Schauder estimate** — proved; [CKMA.Analysis.PDE.EllipticEstimates](CKMA/Analysis/PDE/EllipticEstimates.lean). Interior C²,α regularity and a localized a priori gauge estimate for classical C² solutions of the elliptic equation with Hölder coefficients, including drift and zeroth-order terms and explicit finiteness of the coefficient and forcing gauges.
- **33.18 Interior $W^{2,p}$ estimates** — partial; [CKMA.Analysis.PDE.EllipticEstimates](CKMA/Analysis/PDE/EllipticEstimates.lean). The classical a priori interior Hessian Lᵖ bound is proved for continuous leading and bounded measurable lower-order coefficients. The estimate for general strong W²,ᵖ solutions remains.
- **33.23 Comparison and uniqueness** — proved; [CKMA.Analysis.PDE.Viscosity.Comparison](CKMA/Analysis/PDE/Viscosity/Comparison.lean). Comparison on bounded domains for upper-semicontinuous subsolutions and lower-semicontinuous supersolutions with ordered boundary values, continuous forcing, positive linear zeroth-order coefficient and autonomous continuous degenerate ellipticity.
- **33.30 Evans–Krylov theorem** — partial; [CKMA.Analysis.PDE.Viscosity](CKMA/Analysis/PDE/Viscosity.lean). Actual viscosity solutions of a convex or concave uniformly elliptic Hessian equation with Hölder forcing. Interior regularity and the quantitative estimate are proved in dimensions zero and one.
- **33.34 $p$-harmonic regularity** — partial; [CKMA.Analysis.PDE.EllipticEstimates.PHarmonic](CKMA/Analysis/PDE/EllipticEstimates/PHarmonic.lean). The locally C¹,α representative and nonnegative Harnack estimate are proved for p=2 in every positive dimension and for every finite p>1 in dimension one. Nonquadratic exponents in dimensions at least two remain admitted.
- **34.9 Kružkov existence and uniqueness** — partial; [CKMA.Analysis.PDE.Entropy](CKMA/Analysis/PDE/Entropy.lean). Spacetime-almost-everywhere uniqueness is proved for bounded Kružkov solutions with C¹ flux and the prescribed local initial trace. Existence and the maximum principle are proved for affine flux and bounded measurable initial data.
- **34.14 Hopf–Lax formula** — partial; [CKMA.Analysis.PDE.Entropy](CKMA/Analysis/PDE/Entropy.lean). Extended Legendre transform, finite Hopf–Lax infimum, first-order viscosity solution and initial attainment for superlinear convex Hamiltonians and Lipschitz initial data. The spatial derivative and entropy-solution bridge remains.
- **34.24 Homogeneous Strichartz estimate** — partial; [CKMA.Analysis.PDE.Schrodinger](CKMA/Analysis/PDE/Schrodinger.lean). The global mixed-norm estimate for the actual free Fourier evolution of Schwartz data is proved for every admissible pair, including q=2, q=∞ and the one-dimensional spatial L∞ case. A bundled L² operator extension remains.
- **34.32 Virial blowup criterion** — partial; [CKMA.Analysis.PDE.Schrodinger.Virial](CKMA/Analysis/PDE/Schrodinger/Virial.lean). The exact focusing virial identity is proved for jointly C³ Schwartz slices with locally uniform rapid derivative decay. The energy-class finite-variance approximation and finite-time breakdown conclusion remain.
- **34.54 Leray–Hopf existence** — partial; [CKMA.Analysis.PDE.NavierStokes](CKMA/Analysis/PDE/NavierStokes.lean). The general global Euclidean three-dimensional statement uses actual L² velocity curves with distributional momentum and incompressibility and finite dissipation. Existence for zero initial data and strong initial continuity of all such solutions are proved.
- **34.55 Two-dimensional viscous uniqueness** — partial; [CKMA.Analysis.PDE.NavierStokes](CKMA/Analysis/PDE/NavierStokes.lean). Existence and uniqueness for zero initial data. For general planar Leray–Hopf solutions the spacetime L⁴ and dissipation bounds, strong right continuity almost everywhere, and solenoidal approximation and convection cancellation are proved. The general nonzero-data claim remains.
- **34.70 Boltzmann's $H$ theorem** — partial; [CKMA.Analysis.PDE.Boltzmann](CKMA/Analysis/PDE/Boltzmann.lean). The hard-sphere collision identity and nonnegativity of entropy production hold for strictly positive densities under absolute integrability of the four logarithmic collision weights. Zero-density extension and spatial transport entropy remain.
- **35.9 Newton–Kantorovich convergence** — partial; [CKMA.Analysis.Nonlinear.Newton](CKMA/Analysis/Nonlinear/Newton.lean). Real or complex scalars. Concrete totalized Newton iteration, majorant-radius convergence for Lη < 1/2 including the L=0 limiting radius, with regular iterates and the a-priori error bound against the scalar majorant, and local quadratic convergence. The initial step is controlled by a norm bound. A separate affine one-step corollary is not stated.
- **35.12 Brouwer fixed-point theorem** — proved; [CKMA.Analysis.Nonlinear.FixedPoint](CKMA/Analysis/Nonlinear/FixedPoint.lean).
- **35.13 Schauder fixed-point theorem** — statement; [CKMA.Analysis.Nonlinear.FixedPoint](CKMA/Analysis/Nonlinear/FixedPoint.lean). Nonempty closed convex subset of a Banach space and continuous self-map with relatively compact total image; the domain may be unbounded.
- **35.15 Kakutani–Fan–Glicksberg theorem** — proved; [CKMA.Analysis.Nonlinear.FixedPoint](CKMA/Analysis/Nonlinear/FixedPoint.lean). Upper-hemicontinuous multifunction on a nonempty compact convex set in a locally convex Hausdorff space, with nonempty closed convex values in that set.
- **35.21 Browder–Göhde–Kirk theorem** — proved; [CKMA.Analysis.Nonlinear.FixedPoint](CKMA/Analysis/Nonlinear/FixedPoint.lean). Nonexpansive self-maps of nonempty closed bounded convex subsets of uniformly convex real Banach spaces. The proof uses the unique asymptotic center of a bounded orbit.
- **35.32 Minty's range theorem** — proved; [CKMA.Analysis.Nonlinear.Monotone](CKMA/Analysis/Nonlinear/Monotone.lean). Hilbert graphs and positive-scale resolvent fibers; one/every scale equivalence, fiber uniqueness from monotonicity, and existence of resolvents.
- **35.40 Browder–Minty surjectivity** — statement; [CKMA.Analysis.Nonlinear.Monotone.Variational](CKMA/Analysis/Nonlinear/Monotone/Variational.lean). Bounded-on-bounded, hemicontinuous monotone dual-valued map on a reflexive real Banach space, with coercivity in the dual pairing; strict-monotonicity injectivity is proved.
- **35.45 Existence for variational inequalities** — statement; [CKMA.Analysis.Nonlinear.Monotone.Variational](CKMA/Analysis/Nonlinear/Monotone/Variational.lean). Both bounded closed convex and unbounded coercive variants in reflexive real Banach spaces; explicit forcing and basepoint-relative coercivity.
- **36.1 Euler–Lagrange equation** — partial; [CKMA.Analysis.Variational.EulerLagrange](CKMA/Analysis/Variational/EulerLagrange.lean). Proved weak first variation: for a Lagrangian differentiable in (u, Du), measurable varied actions, an integrable action and an integrable local bound on the varied first-variation integrands, a local minimizer along u + tφ has an integrable first-variation integrand with zero integral. Derivation from growth bounds and the classical Euler-Lagrange PDE remain.
- **36.35 Mountain-pass theorem** — proved; [CKMA.Analysis.Variational.MountainPass](CKMA/Analysis/Variational/MountainPass.lean). Concrete continuous path class and real minimax level; C1 Banach functional with the Palais-Smale condition only at that level.
- **37.4 Frostman's lemma** — partial; [CKMA.Analysis.GeometricMeasure.Dimension.Frostman](CKMA/Analysis/GeometricMeasure/Dimension/Frostman.lean). Both directions of the compact Euclidean theorem at every positive exponent are proved. The proof constructs a supported Frostman probability from positive Hausdorff measure by weighted ball covers. A separate definition of Hausdorff content and an explicit dimension corollary remain.
- **37.8 Projection dimension theorem** — partial; [CKMA.Analysis.GeometricMeasure.Dimension](CKMA/Analysis/GeometricMeasure/Dimension.lean). Planar Borel sets and angular projections to a line, including positive projected length above dimension one. Higher-dimensional Grassmannian formulations remain.
- **37.21 Besicovitch–Federer projection theorem** — partial; [CKMA.Analysis.GeometricMeasure.Dimension](CKMA/Analysis/GeometricMeasure/Dimension.lean). Planar Borel sets of finite one-dimensional Hausdorff measure; pure unrectifiability is tested on actual Lipschitz curves, and projected length vanishes almost everywhere. Higher dimensions remain.
- **37.24 BV compactness** — partial; [CKMA.Analysis.BoundedVariation.Compactness](CKMA/Analysis/BoundedVariation/Compactness.lean). Whole-space BV families supported in a fixed compact set, uniform L1-plus-variation bound, strong L1 subsequence convergence, and lower semicontinuity. Uses TauCeti variation. The global bounded-Lipschitz-domain extension/compactness interface remains.
- **37.30 Coarea for BV** — upstream; TauCeti `TauCeti.totalVariationOn_eq_lintegral_perimeter`. Upstream: TauCeti.totalVariationOn_eq_lintegral_perimeter, for real functions locally integrable on an open subset of a finite-dimensional real inner product space with an additive Haar measure: TauCeti total variation equals the extended integral over levels of the TauCeti perimeters of the superlevel sets, finite or infinite.
- **38.17 Equilibrium measure** — partial; [CKMA.Analysis.Potential.Capacity](CKMA/Analysis/Potential/Capacity.lean). Variational compact and outer Newtonian capacities agree. A compact set of capacity zero has the zero measure as its unique equilibrium charge. Positive-capacity existence and uniqueness remain.
- **38.20 Choquet properties** — proved; [CKMA.Analysis.Potential.Capacity](CKMA/Analysis/Potential/Capacity.lean). Monotonicity, continuity from below on increasing sets and from above on decreasing compact sets, countable subadditivity, and capacitability of analytic sets, including Borel sets.
- **38.28 Perron–Wiener resolutivity** — partial; [CKMA.Analysis.Potential.Capacity](CKMA/Analysis/Potential/Capacity.lean). On bounded open Euclidean sets with every boundary point regular, the lower and upper Perron solutions agree and every interior point has a unique representing boundary probability measure. On arbitrary bounded open sets the measure theorem follows from resolutivity, which remains admitted there.
- **38.30 Wiener's criterion** — statement; [CKMA.Analysis.Potential.Capacity](CKMA/Analysis/Potential/Capacity.lean). Bounded open Euclidean sets in dimension at least three, without connectedness; boundary regularity is actual Perron attainment, with concrete annular pieces and divergent capacity series.
- **39.73 Self-similar attractors** — proved; [CKMA.Dynamics.IteratedFunctionSystem](CKMA/Dynamics/IteratedFunctionSystem.lean). Nonempty complete metric ambient space and finite contractions; the compact attractor uses a nonempty family. Invariant probabilities allow nonnegative weights summing to one, including zeros, and uniqueness is among all invariant Borel probabilities.
- **40.25 Laurent expansion** — partial; [CKMA.Analysis.Complex.Laurent](CKMA/Analysis/Complex/Laurent.lean). Extended outer radius R ≤ ∞, values in a complex normed space. Existence with coefficients on any intermediate circle is TauCeti's Laurent theorem; normal convergence on compact subsets of the annulus and, for nonnegative inner radius, uniqueness of normally convergent expansions as the circle coefficients are stated here.
- **40.29 Great Picard theorem** — partial; [CKMA.Analysis.Complex.PlaneApproximation.Picard](CKMA/Analysis/Complex/PlaneApproximation/Picard.lean). Holomorphic punctured-disk Great Picard is proved: every finite value is attained infinitely often with at most one exception. The meromorphic spherical two-exception version remains.
- **40.60 Runge approximation on compact sets** — partial; [CKMA.Analysis.Complex.PlaneApproximation](CKMA/Analysis/Complex/PlaneApproximation.lean). Rational approximation is proved when prescribed finite poles meet every bounded complementary component and infinity is permitted through a polynomial part. The formulation that forbids a pole at infinity remains.
- **40.62 Mergelyan's theorem** — partial; [CKMA.Analysis.Complex.PlaneApproximation](CKMA/Analysis/Complex/PlaneApproximation.lean). Polynomial approximation is proved for convex compact sets with nonempty interior and for functions holomorphic on a neighborhood of a compact set with connected complement. The general case of continuous data holomorphic only on the interior remains.
- **40.63 Mittag–Leffler theorem** — proved; [CKMA.Analysis.Complex.PlaneApproximation](CKMA/Analysis/Complex/PlaneApproximation.lean). Principal parts on any subset A of an arbitrary plane set Ω with Aᶜ codiscrete within Ω, given as polynomials in the reciprocal coordinate with constant term allowed; one function meromorphic on Ω and holomorphic on Ω \ A, differing from each principal part by an analytic germ on a punctured neighborhood.
- **40.64 Weierstrass zero theorem** — proved; [CKMA.Analysis.Complex.PlaneApproximation](CKMA/Analysis/Complex/PlaneApproximation.lean). Exact zero sets and prescribed positive analytic orders on locally finite data in an arbitrary open subset of the plane.
- **41.10 Hadamard factorization** — statement; [CKMA.Analysis.Complex.EntireGrowth](CKMA/Analysis/Complex/EntireGrowth.lean). Nonzero entire functions with growth order at most a real ρ; genus and polynomial degree at most ρ, an optional zero list allowing finite lists, explicit summability and locally uniform product convergence.
- **41.26 Cartwright zero distribution** — statement; [CKMA.Analysis.Complex.EntireGrowth](CKMA/Analysis/Complex/EntireGrowth.lean). Exponential-type Cartwright functions, multiplicity counting and real-axis-sector concentration. Extended logarithms retain negative infinity at zeros in the indicator.
- **41.38 Logarithmic derivative lemma** — partial; [CKMA.Analysis.Complex.EntireGrowth](CKMA/Analysis/Complex/EntireGrowth.lean). The first-order logarithmic derivative estimate is proved for meromorphic functions and the fixed higher-order estimates are proved for entire functions, with a finite-linear-measure exceptional set. Higher meromorphic orders and the separate finite-order O(log r) corollary remain.
- **41.48 Five-value theorem** — partial; [CKMA.Analysis.Complex.EntireGrowth](CKMA/Analysis/Complex/EntireGrowth.lean). The entire-function case is proved for four distinct shared finite preimage sets, with g nonconstant. The common omitted spherical value infinity is the fifth shared value. The general meromorphic theorem remains.
- **42.1 Hardy boundary realization beyond radial $H^2$ convergence** — proved; [CKMA.Analysis.Complex.Hardy](CKMA/Analysis/Complex/Hardy.lean). With normalized angular measure, nontangential limits and exact norm identities for every Hardy exponent, including H∞. Radial convergence in Lᵖ holds for each finite p > 0.
- **42.7 Canonical factorization** — partial; [CKMA.Analysis.Complex.Hardy](CKMA/Analysis/Complex/Hardy.lean). Existence of the canonical factorization at every finite positive Hardy exponent, including the Blaschke factor carrying the zeros, unimodular phase, singular inner factor and outer factor. Uniqueness up to phases remains.
- **42.20 Carleson embedding theorem** — proved; [CKMA.Analysis.Complex.CarlesonInterpolation](CKMA/Analysis/Complex/CarlesonInterpolation.lean). For finite measures on the disk, the normalized-arc Carleson box condition and the Hardy embedding are equivalent for each positive finite exponent.
- **42.24 Carleson interpolation theorem** — proved; [CKMA.Analysis.Complex.CarlesonInterpolation](CKMA/Analysis/Complex/CarlesonInterpolation.lean). For distinct sequences in the disk, a common supremum norm bound for interpolation of all data of norm at most one is equivalent to uniform separation. Separation uses the infimum of finite nonnegative products.
- **42.26 Nevanlinna–Pick theorem** — proved; [CKMA.Analysis.Complex.CarlesonInterpolation](CKMA/Analysis/Complex/CarlesonInterpolation.lean). Complex positive-semidefinite Pick matrices characterize finite disk interpolation with supremum at most one, including empty data and targets on the unit circle.
- **42.27 Corona theorem** — statement; [CKMA.Analysis.Complex.CarlesonInterpolation](CKMA/Analysis/Complex/CarlesonInterpolation.lean). Finite families with uniform bound M and positive corona lower bound delta; solution bounds depend only on n, delta and M.
- **42.51 Bergman kernel** — partial; [CKMA.Analysis.Complex.Bergman](CKMA/Analysis/Complex/Bergman.lean). Normalized weighted measure, principal-power kernel, and the weighted monomial norm. The reproducing formula and closedness of the holomorphic L² carrier are proved. Orthonormal-basis and coefficient-completeness interfaces remain.
- **42.52 Bergman projection** — partial; [CKMA.Analysis.Complex.Bergman](CKMA/Analysis/Complex/Bergman.lean). The L² orthogonal projection and the Lᵖ integral bound for 1 < p < ∞ are proved on the unit ball. The analytic-range and surjectivity interface for general p remains.
- **42.82 Fock sampling density** — partial; [CKMA.Analysis.Complex.Fock](CKMA/Analysis/Complex/Fock.lean). The upper sampling inequality is proved for every separated set, with explicit bound e^(α ρ²)/(α ρ²) when the separation is 2ρ. The sharp lower sampling criterion and its converse remain.
- **43.1 Grönwall area theorem** — proved; [CKMA.Analysis.Complex.Univalent](CKMA/Analysis/Complex/Univalent.lean). Exterior schlicht functions normalized at infinity, actual contour-defined Laurent coefficients, nonnegative coefficient energy and the omitted Lebesgue area.
- **43.3 Koebe quarter theorem** — proved; [CKMA.Analysis.Complex.Univalent](CKMA/Analysis/Complex/Univalent.lean). Normalized analytic schlicht functions on the disk; sharpness witnessed by the explicit Koebe function.
- **43.5 Distortion theorem** — proved; [CKMA.Analysis.Complex.Univalent](CKMA/Analysis/Complex/Univalent.lean). Sharp two-sided bounds on the derivative of a normalized schlicht function at every point of the unit disk.
- **43.8 de Branges's theorem** — partial; [CKMA.Analysis.Complex.Univalent](CKMA/Analysis/Complex/Univalent.lean). For n = 2 the coefficient bound and extremal Koebe rotation are proved. The coefficient bounds and rigidity for n > 2 remain.
- **43.21 Loewner–Kufarev equation** — proved; [CKMA.Analysis.Complex.Univalent](CKMA/Analysis/Complex/Univalent.lean). Radial chains of normalized univalent disk maps with derivative eᵗ at zero and nested images. The measurable normalized Herglotz field works for all disk points on one full-measure time set, without assuming time regularity.
- **43.31 Nehari sufficient bound** — partial; [CKMA.Analysis.Complex.Univalent](CKMA/Analysis/Complex/Univalent.lean). The exact Schwarzian bound two implies injectivity for locally univalent holomorphic disk functions. The meromorphic spherical formulation remains.
- **44.38 Measurable Riemann mapping theorem** — statement; [CKMA.Analysis.ComplexGeometry.Beltrami](CKMA/Analysis/ComplexGeometry/Beltrami.lean). Weak W^(1,2)-local Beltrami solutions among plane homeomorphisms, normalized at zero and one; a plane homeomorphism fixes infinity on one-point compactification. The quasiconformal constant is (1+k)/(1-k).
- **44.49 Astala area distortion** — partial; [CKMA.Analysis.ComplexGeometry.Beltrami](CKMA/Analysis/ComplexGeometry/Beltrami.lean). Disk self-maps fixing zero that are restrictions of plane homeomorphisms, with the 1/K area exponent. Exponent optimality and a standalone disk-homeomorphism API remain.
- **45.1 Hartogs separate analyticity** — proved; [CKMA.Analysis.ComplexGeometry.HartogsWeierstrass](CKMA/Analysis/ComplexGeometry/HartogsWeierstrass.lean). Separate coordinate holomorphy on open subsets of finite complex coordinate spaces, without assumed continuity; includes zero-dimensional spaces.
- **45.2 Polydisk Taylor expansion and estimates** — partial; [CKMA.Analysis.Complex.Polydisc](CKMA/Analysis/Complex/Polydisc.lean). Unequal-polyradius normal series, contour coefficients, coefficient Cauchy estimates, and the Weierstrass theorem are proved. The mixed-derivative/coefficient identity remains.
- **45.5 Hartogs extension** — proved; [CKMA.Analysis.ComplexGeometry.HartogsWeierstrass](CKMA/Analysis/ComplexGeometry/HartogsWeierstrass.lean). Compact holes in open sets of dimension at least two, with connected complement; the open set is then connected. Uniqueness is equality on the domain rather than equality of arbitrary global extensions.
- **45.7 Weierstrass preparation** — proved; [CKMA.Analysis.ComplexGeometry.HartogsWeierstrass](CKMA/Analysis/ComplexGeometry/HartogsWeierstrass.lean). Convergent complex germs on a product of base coordinates and one final coordinate, finite final-coordinate order, monic distinguished polynomial and holomorphic unit. Uniqueness is germ equality; degree zero is allowed.
- **45.8 Weierstrass division** — proved; [CKMA.Analysis.ComplexGeometry.HartogsWeierstrass](CKMA/Analysis/ComplexGeometry/HartogsWeierstrass.lean). Analytic quotient and polynomial remainder germs for concrete distinguished coefficients, with unique germ data and degree-zero edge case.
- **45.20 Oka–Weil approximation** — partial; [CKMA.Analysis.ComplexGeometry.HartogsWeierstrass](CKMA/Analysis/ComplexGeometry/HartogsWeierstrass.lean). Polynomially convex compact subsets of affine C^n, actual multivariate polynomial hulls and polynomial approximants. General Stein manifolds remain.
- **46.6 Repelling cycles are dense** — partial; [CKMA.Dynamics.Complex.PolynomialJulia](CKMA/Dynamics/Complex/PolynomialJulia.lean). For polynomials of degree at least two, every Julia point has dense backward orbit, the closure of repelling periodic points is contained in the Julia set, and attracting periodic points are excluded. Density of the repelling periodic points and general rational maps remain.
- **46.10 Koenigs linearization** — proved; [CKMA.Dynamics.Complex.Linearization](CKMA/Dynamics/Complex/Linearization.lean). Coordinates are germs of analytic maps at a fixed point; uniqueness is eventual equality, with nonzero multiplier of norm different from one.
- **46.11 Böttcher's theorem** — proved; [CKMA.Dynamics.Complex.Linearization](CKMA/Dynamics/Complex/Linearization.lean). Exact order is expressed by f=z^k*g near zero, with g analytic and g(0) nonzero; the prescribed derivative c satisfies c^(k-1)=g(0).
- **46.29 Connectedness criterion** — partial; [CKMA.Dynamics.Complex.PolynomialJulia](CKMA/Dynamics/Complex/PolynomialJulia.lean). For polynomials of degree at least two, the filled Julia set is connected exactly when its boundary is connected. The criterion in terms of all finite critical orbits remains.
- **46.40 Mandelbrot connectedness** — partial; [CKMA.Dynamics.Complex.Mandelbrot](CKMA/Dynamics/Complex/Mandelbrot.lean). The radius-two escape criterion and compactness of the Mandelbrot set are proved. Mandelbrot connectedness remains admitted, and the Julia connectedness equivalence depends on the general polynomial critical-orbit criterion.
- **46.58 Eremenko escaping theorem** — partial; [CKMA.Dynamics.Complex.EscapingSet](CKMA/Dynamics/Complex/EscapingSet.lean). The escaping set of a transcendental entire function is nonempty and every connected component of its closure is unbounded. The identification of its boundary with the Julia set remains.
- **47.6 Chebyshev alternation theorem** — partial; [CKMA.Analysis.Approximation.Polynomial](CKMA/Analysis/Approximation/Polynomial.lean). Uniform polynomial approximation on [-1,1], including existence/uniqueness and alternation; the generalized Haar-space criterion remains.
- **47.13 Müntz–Szász theorem** — proved; [CKMA.Analysis.Approximation.Polynomial.Muntz](CKMA/Analysis/Approximation/Polynomial/Muntz.lean). Uniform density in real C([0,1]) of the span of one and a strictly increasing sequence of positive powers, characterized by nonsummability of their reciprocal exponents. The exponents may be bounded.
- **47.17 Korovkin theorem** — proved; [CKMA.Analysis.Approximation.Korovkin](CKMA/Analysis/Approximation/Korovkin.lean). Real continuous functions on [0,1]; the complex-linear extension by components is not separately stated.
- **47.20 Jackson's trigonometric theorem** — partial; [CKMA.Analysis.Approximation.Trigonometric.Jackson](CKMA/Analysis/Approximation/Trigonometric/Jackson.lean). The direct estimate is proved for continuous periodic representatives, using concrete angular trigonometric polynomials, with constants uniform in 1 ≤ p ≤ ∞. The general finite-p Lp interface remains.
- **47.21 Inverse trigonometric estimate** — partial; [CKMA.Analysis.Approximation.Trigonometric.Inverse](CKMA/Analysis/Approximation/Trigonometric/Inverse.lean). The inverse smoothness estimate is proved for continuous periodic functions with constants uniform in 1 ≤ p ≤ ∞. The general finite-p Lp interface remains.
- **47.23 Bernstein derivative inequality** — proved; [CKMA.Analysis.Approximation.Trigonometric](CKMA/Analysis/Approximation/Trigonometric.lean). Sharp constant at all derivative orders and degrees in angular normalization. The original Lean declaration covers every positive exponent, including 0 < p < 1 and p = ∞.
- **47.24 Markov inequality** — proved; [CKMA.Analysis.Approximation.Polynomial](CKMA/Analysis/Approximation/Polynomial.lean). The first-derivative bound on all of [-1,1] for every degree n, with the constant n² attained by the Chebyshev polynomial.
- **47.35 Chebyshev interpolation stability** — proved; [CKMA.Analysis.Approximation.InterpolationStability](CKMA/Analysis/Approximation/InterpolationStability.lean). Chebyshev-extrema Lebesgue constants and the general Lebesgue near-best interpolation inequality; log(n+1) includes degree zero.
- **47.40 Newman's theorem** — proved; [CKMA.Analysis.Approximation.Polynomial](CKMA/Analysis/Approximation/Polynomial.lean). For absolute value on [-1,1], the best pole-free real type-(n,n) rational error has two-sided root-exponential bounds, and the best polynomial error has two-sided 1/n bounds.
- **48.4 Favard's theorem** — partial; [CKMA.Analysis.OrthogonalPolynomial.MomentExistence](CKMA/Analysis/OrthogonalPolynomial/MomentExistence.lean). The monic Jacobi recurrence with positive edge coefficients has a probability orthogonality measure of infinite support and all finite moments. The separate determination of each moment by the coefficients and total mass remains.
- **48.6 Real and simple zeros** — proved; [CKMA.Analysis.OrthogonalPolynomial.Basic](CKMA/Analysis/OrthogonalPolynomial/Basic.lean).
- **48.14 Gauss quadrature** — partial; [CKMA.Analysis.OrthogonalPolynomial.Basic](CKMA/Analysis/OrthogonalPolynomial/Basic.lean). Positive unique weights at prescribed distinct roots, exactness and Christoffel formula; uniqueness with varying nodes up to permutation remains.
- **48.32 Hamburger theorem** — proved; [CKMA.Analysis.OrthogonalPolynomial.MomentExistence](CKMA/Analysis/OrthogonalPolynomial/MomentExistence.lean). All finite Hankel matrices are positive semidefinite iff a finite positive Borel measure represents every real moment. Zero mass is included.
- **48.33 Stieltjes theorem** — proved; [CKMA.Analysis.OrthogonalPolynomial.MomentExistence](CKMA/Analysis/OrthogonalPolynomial/MomentExistence.lean). Both unshifted and once-shifted Hankel positivity, with support on [0,infinity).
- **48.34 Hausdorff theorem** — proved; [CKMA.Probability.Moments.Hausdorff](CKMA/Probability/Moments/Hausdorff.lean). Finite measures, including mass zero; concrete forward differences, Bernstein weights and discrete approximants.
- **48.36 Moment Carleman criteria** — proved; [CKMA.Analysis.OrthogonalPolynomial.MomentExistence.Carleman](CKMA/Analysis/OrthogonalPolynomial/MomentExistence/Carleman.lean). Hamburger and Stieltjes Carleman divergence criteria give uniqueness among existing real and half-line representing measures, respectively. Extended inverse powers include zero moments.
- **49.6 Gamma multiplication beyond duplication** — partial; [CKMA.Analysis.SpecialFunctions.Classical.GammaMultiplication](CKMA/Analysis/SpecialFunctions/Classical/GammaMultiplication.lean). The product identity is stated for every positive integer multiplier and every complex z, poles included, where both sides vanish under Mathlib's Γ(−n)=0; it restates TauCeti's Complex.prod_Gamma_add_div. A separately stated meromorphic-function identity remains.
- **49.13 Gauss equation** — proved; [CKMA.Analysis.SpecialFunctions.Classical.Hypergeometric](CKMA/Analysis/SpecialFunctions/Classical/Hypergeometric.lean). Denominator parameter avoids nonpositive integers; regular singularity allows removable/ordinary degenerate cases.
- **49.26 Second solution** — proved; [CKMA.Analysis.SpecialFunctions.BesselAiryMittagLeffler.BesselY](CKMA/Analysis/SpecialFunctions/BesselAiryMittagLeffler/BesselY.lean). Connection formula at nonintegral complex orders and its limit at every integer for nonzero argument. The principal-slit-plane ODE and normalized Wronskian hold for all complex orders. Includes both Hankel functions.
- **49.30 Bessel generating function** — proved; [CKMA.Analysis.SpecialFunctions.Classical.BesselGenerating](CKMA/Analysis/SpecialFunctions/Classical/BesselGenerating.lean).
- **49.36 Airy representation** — proved; [CKMA.Analysis.SpecialFunctions.BesselAiryMittagLeffler.Airy.Oscillatory](CKMA/Analysis/SpecialFunctions/BesselAiryMittagLeffler/Airy/Oscillatory.lean). The Gamma-normalized initial-value power series solves Airy’s equation. For every real argument the truncated cosine integrals converge to its real part.
- **49.76 Mittag–Leffler entire functions** — partial; [CKMA.Analysis.SpecialFunctions.BesselAiryMittagLeffler](CKMA/Analysis/SpecialFunctions/BesselAiryMittagLeffler.lean). Convergence, entireness and E_(1,1)=exp are proved for positive real alpha and complex beta. The exact entire-function order 1/alpha remains.
- **50.6 Borel–Ritt theorem** — proved; [CKMA.Analysis.Asymptotics.Expansions](CKMA/Analysis/Asymptotics/Expansions.lean). Concrete rotated sectors of any opening below 2*pi, the condition being vacuous for nonpositive opening, and uniform all-order power remainders on every closed proper subsector.
- **50.9 Watson's lemma** — partial; [CKMA.Analysis.Asymptotics.Expansions](CKMA/Analysis/Asymptotics/Expansions.lean). Finite-order remainder bounds and full Laplace expansions for amplitudes in a real Banach space are proved for positive real alpha under explicit local integrability and exponential tail bounds. Complex alpha with positive real part remains.
- **50.11 Interior Laplace minimum** — partial; [CKMA.Analysis.Asymptotics.Expansions](CKMA/Analysis/Asymptotics/Expansions.lean). The leading one-dimensional interior-minimum Laplace asymptotic is proved on a finite interval with phase C2 on that interval. The scaled limit allows zero amplitude at the minimum. Higher coefficients and remainder expansions remain.
- **50.23 Euler–Maclaurin formula** — proved; [CKMA.Analysis.Asymptotics.EulerMaclaurin](CKMA/Analysis/Asymptotics/EulerMaclaurin.lean). Positive truncation order p; functions of class C^(2p) on [m, n] with values in a real Banach space, derivatives taken within [m, n]; integer endpoints m ≤ n, including equality. The displayed remainder is false at p=0, which is excluded.
- **50.29 Karamata Tauberian theorem** — proved; [CKMA.Analysis.Asymptotics.Expansions.RegularVariation](CKMA/Analysis/Asymptotics/Expansions/RegularVariation.lean). Positive measures supported on the nonnegative half-line with integrable Laplace weights at every positive parameter, local finiteness following, and slowly varying functions with no measurability assumption. Includes rho=0.
- **50.45 Borel–Laplace theorem** — partial; [CKMA.Analysis.Asymptotics.BorelLaplace](CKMA/Analysis/Asymptotics/BorelLaplace.lean). A single Laplace ray gives a holomorphic sum on the strict decay domain and a uniform first-order remainder on closed centered subsectors of opening less than π. For a Borel continuation of opening β, the sectorial theorem asks for any fixed opening strictly between π and π + β. Gluing the raywise sums and proving the full remainder bounds remain.
