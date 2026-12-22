# The second moment of the supremum for a stochastic Allen–Cahn equation with critical quadratic noise, and quasi-medians with three cones

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/conical_quasimedian_and_critical_variational_blowup.pdf` by Dmitry Serikov.

Scope: the paper shows that for `du = (Δu + u - u³) dt + √2 u² dW` on the torus with a positive constant
initial value `E sup_{t ≤ T} ‖u(t)‖² = ∞` for every `T > 0`. This answers two questions of A. Agresti and M. Veraar
(arXiv:2501.18561, Problems 4 and 5 on `L²`-moments in the variational setting) in the negative. The theorem and this answer are due to
Y. Shmalo ([preprint of 11 October 2026](https://doi.org/10.13140/RG.2.2.30423.43683), also
[Zenodo 23329493](https://zenodo.org/records/23329493)). This repository contains a different proof and a formalisation of its main step.
The proof has two steps, and **only the second one is formalised**:

1. *(on paper, as in Shmalo's preprint)* the equation satisfies the hypotheses of the well-posedness theorem of Agresti and Veraar
   (Assumption 6.1 and Theorem 6.4); its solution is constant in space and positive; by Itô's formula `x = 1/u` solves
   `dx = (3/x - x) dt - √2 dW`;
2. *(in Lean)* for every positive solution of `x_t = a + ∫₀ᵗ (3/x_u - x_u) du - √2 W_t`, with a Brownian motion `W` and
   an adapted process `x`, one has `E sup_{t ≤ T} x_t⁻² = ∞`.

The noise in the equation for `x` is additive, so that it is stated without a stochastic integral. No Lean statement of
this repository mentions a stochastic partial differential equation or a stochastic integral. The word "blowup" in the name of
the repository refers to the second moment of the supremum; the solutions themselves do not explode.

## Results

* `lintegral_iSup_inv_sq`: `E sup_{t ≤ T} x_t⁻² = ∞` for positive solutions (`IsPositiveSolution`) of the equation above, with
  respect to any filtration and any Brownian motion for it (`IsFilteredBrownian`). `lintegral_iSup_sq_reciprocal` is the
  statement for `y = 1/x`, and `no_continuity_at_zero` the statement for a sequence with initial values tending to zero.
* `gauss4_inv_normSq`: `E |b + N|⁻² = |b|⁻² (1 - exp(-|b|²/(2S)))` for a centred normal vector `N` in `ℝ⁴` with covariance `S·1`.
* `IsBrownian4.lintegral_iSup_inv`, `reciprocalRadial_second_moment`, `reciprocalRadial_iSup`: the supremum of `|b + β_s|⁻²` along
  a four-dimensional Brownian motion, and the process `e^t / |b + β_{e^{2t}-1}|`. That this process has the law of the solution
  `y` is explained in a remark of the paper and is not formalised.
* `sperner_triangle`, `kkm_triangle`: Sperner's lemma and the Knaster–Kuratowski–Mazurkiewicz theorem for a triangle.
* `conical_proportions`, `conical_quasimedian_one_third`: three closed cones of angle `2π/3` with prescribed directions can be
  translated so that they carry at least the proportions `c₀, c₁, c₂ > 0`, `c₀ + c₁ + c₂ = 1`, of a given Borel probability
  measure on the plane; in particular one third each. `conical_proportions_eq`: equality for absolutely continuous measures.
  `one_third_optimal`: the constant `1/3` is optimal for absolutely continuous measures.

## Relation to earlier work

* The question whether `1/4` can be replaced by `1/3` for three cones was raised in a remark of T. Hytönen and L. Wu
  (arXiv:2511.02686). The answer is contained in classical theorems: F. Levi (1930) for equal parts and K. Kuratowski and
  H. Steinhaus (1953) for prescribed proportions, both for absolutely continuous measures (see also K. Borsuk (1953) and the survey of
  E. Roldán-Pensado and P. Soberón, arXiv:2010.00478, from which these theorems are quoted).
* That `|b + β_s|⁻²` is a local martingale but not a martingale in dimension four is classical. The square of the solution is
  the reciprocal of a Cox–Ingersoll–Ross process. The application to the two questions is due to Shmalo (see above).
  That proof uses the Bessel process of dimension four and gives two-sided bounds for the tail; the proof given here uses the function
  `x⁻² e^{-μx}` along a finite grid and passes to the limit, without stochastic integrals. According to its Section 6, the Lean file
  accompanying that preprint covers nine auxiliary steps only.

* Formal developments: the notion of standard real Brownian motion in `IsFilteredBrownian` is taken from Mathlib
  (`ProbabilityTheory.IsBrownianReal`). The library [TauCeti](https://github.com/TauCetiProject/TauCeti) (revision `1bdd5e16ef6a`)
  contains more general versions of the two combinatorial theorems (Sperner's lemma in every dimension, `odd_card_fullyLabelledCells`;
  the theorem of Knaster, Kuratowski and Mazurkiewicz in normed spaces, `knaster_kuratowski_mazurkiewicz`), the ham sandwich theorem,
  Wiener measure, Itô's formula for functions of a Brownian motion, Brownian motion with respect to a filtration
  (`IsFilteredPreBrownianReal`), and the criterion that a dominated local martingale is a martingale
  (`martingale_of_locally_martingale_of_dominated`). The existence of Brownian motion was also formalised by R. Degenne, D. Ledvinka,
  E. Marion and P. Pfaffelhuber (arXiv:2511.20118). Nothing from these developments is used; the case of a triangle is proved here
  independently, in order to depend on Mathlib only.

## Not contained

* In Lean: Itô's formula, stochastic integrals, the well-posedness theorem for stochastic evolution equations, the existence of
  a Brownian motion and of a positive solution of the equation for `x`, the identification of its law, a bound for the tail of the
  supremum.
* On paper: the question on continuous dependence for noise coefficients of linear growth, or more generally under the
  strengthened coercivity condition. It is not touched by the example.

## Modules

| Module | Content |
|---|---|
| `Sperner` | Sperner's lemma and the theorem of Knaster, Kuratowski and Mazurkiewicz for a triangle |
| `ConicalQuasiMedian` | three cones with prescribed directions |
| `TestFunction` | the function `x⁻² e^{-μx}`, Taylor bounds, one step |
| `DiscreteEstimate` | the estimate along a finite grid |
| `CriticalEquation` | the equation with additive noise, the passage to the limit, the main theorem |
| `FourDimensional` | the Gaussian identity and the Brownian motion in dimension four |

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
python3 scripts/declaration_inventory.py
```

`AxiomAudit.lean` prints the axioms of every declaration; only `propext`, `Classical.choice` and `Quot.sound` occur. The
inventory script compares the declarations in the compiled environment, in `AxiomAudit.lean` and in the paper. The numerical checks
in `scripts/` illustrate the statements and are not used in the proofs.

## License

Apache License 2.0.
