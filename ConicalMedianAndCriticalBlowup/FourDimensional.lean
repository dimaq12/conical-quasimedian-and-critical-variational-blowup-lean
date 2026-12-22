import Mathlib

/-! # The function `|v|⁻²` along a Brownian motion in dimension four

The mean of `|b + N|⁻²` for a centred normal vector `N` in `ℝ⁴`, and the supremum of `|b + B_s|⁻²`. No
stochastic integral and no continuity of the paths is used. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal

namespace ConicalMedianAndCriticalBlowup

/-- The square of the Euclidean norm on `ℝ⁴`. -/
def normSq4 (v : Fin 4 → ℝ) : ℝ := ∑ i, v i ^ 2

lemma normSq4_nonneg (v : Fin 4 → ℝ) : 0 ≤ normSq4 v := sum_nonneg fun _ _ => sq_nonneg _

lemma measurable_normSq4 : Measurable normSq4 := by unfold normSq4; fun_prop

/-- The Gaussian integral of `e^{-αx²}`. -/
lemma lintegral_exp_neg_sq_gaussian (b : ℝ) {S : ℝ≥0} (hS : 0 < S) {α : ℝ} (hα : 0 ≤ α) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-α * (b + x) ^ 2)) ∂(gaussianReal 0 S)
      = ENNReal.ofReal ((√(1 + 2 * α * S))⁻¹ * Real.exp (-(α * b ^ 2 / (1 + 2 * α * S)))) := by
  have hS' : (0 : ℝ) < S := hS
  set D : ℝ := 1 + 2 * α * S with hD
  have hD0 : 0 < D := by positivity
  let v : ℝ≥0 := S / ⟨D, hD0.le⟩
  have hv : v ≠ 0 := by
    have : (0 : ℝ≥0) < ⟨D, hD0.le⟩ := hD0
    exact (div_pos hS this).ne'
  have hv' : (v : ℝ) = S / D := rfl
  have key : ∀ x, gaussianPDF 0 S x * ENNReal.ofReal (Real.exp (-α * (b + x) ^ 2))
      = ENNReal.ofReal ((√D)⁻¹ * Real.exp (-(α * b ^ 2 / D)))
        * gaussianPDF (-(2 * α * S * b) / D) v x := by
    intro x
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [gaussianPDFReal, gaussianPDFReal, hv']
    have e1 : √(2 * Real.pi * (S / D)) = √(2 * Real.pi * S) / √D := by
      rw [← Real.sqrt_div (by positivity)]; congr 1; ring
    have hs : √D ≠ 0 := (Real.sqrt_pos.2 hD0).ne'
    have hs2 : √(2 * Real.pi * S) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [e1, mul_assoc, ← Real.exp_add]
    have e2 : (√D)⁻¹ * Real.exp (-(α * b ^ 2 / D)) * ((√(2 * Real.pi * S) / √D)⁻¹
        * Real.exp (-(x - -(2 * α * S * b) / D) ^ 2 / (2 * (S / D))))
        = (√(2 * Real.pi * S))⁻¹ * Real.exp (-(α * b ^ 2 / D)
          + -(x - -(2 * α * S * b) / D) ^ 2 / (2 * (S / D))) := by
      rw [Real.exp_add]; field_simp
    rw [e2]
    congr 2
    field_simp
    rw [hD]; ring
  rw [gaussianReal_of_var_ne_zero _ hS.ne', lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF _ _) (by fun_prop)]
  simp only [Pi.mul_apply, key]
  rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ hv, mul_one]

/-- The law of the centred normal vector in `ℝ⁴` with covariance `S · 1`. -/
noncomputable def gauss4 (S : ℝ≥0) : Measure (Fin 4 → ℝ) := Measure.pi fun _ => gaussianReal 0 S

instance isProbabilityMeasure_gauss4 (S : ℝ≥0) : IsProbabilityMeasure (gauss4 S) := by unfold gauss4; infer_instance

lemma lintegral_exp_neg_normSq4 (b : Fin 4 → ℝ) {S : ℝ≥0} (hS : 0 < S) {α : ℝ} (hα : 0 ≤ α) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (-α * normSq4 (b + v))) ∂(gauss4 S)
      = ENNReal.ofReal (1 / (1 + 2 * α * S) ^ 2 * Real.exp (-(α * normSq4 b / (1 + 2 * α * S)))) := by
  have hD0 : 0 < 1 + 2 * α * (S : ℝ) := by positivity
  have h1 : ∀ v : Fin 4 → ℝ, ENNReal.ofReal (Real.exp (-α * normSq4 (b + v)))
      = ∏ i, ENNReal.ofReal (Real.exp (-α * (b i + v i) ^ 2)) := by
    intro v
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum, normSq4, mul_sum]
    rfl
  simp only [h1]
  have hm : ∀ i, Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-α * (b i + x) ^ 2)) := fun i => by
    fun_prop
  have hprod : ∫⁻ v, ∏ i, ENNReal.ofReal (Real.exp (-α * (b i + v i) ^ 2)) ∂(gauss4 S)
      = ∏ i, ∫⁻ x, ENNReal.ofReal (Real.exp (-α * (b i + x) ^ 2)) ∂(gaussianReal 0 S) := by
    have hind : iIndepFun (fun i (v : Fin 4 → ℝ) => ENNReal.ofReal (Real.exp (-α * (b i + v i) ^ 2)))
        (gauss4 S) := iIndepFun_pi (μ := fun _ : Fin 4 => gaussianReal 0 S) fun i => (hm i).aemeasurable
    have h2 := lintegral_prod_eq_prod_lintegral_of_indepFun univ
      (fun i (v : Fin 4 → ℝ) => ENNReal.ofReal (Real.exp (-α * (b i + v i) ^ 2))) hind
      fun i => (hm i).comp (measurable_pi_apply i)
    rw [h2]
    refine prod_congr rfl fun i _ => ?_
    exact (measurePreserving_eval (fun _ : Fin 4 => gaussianReal 0 S) i).lintegral_comp (hm i)
  rw [hprod]
  simp only [lintegral_exp_neg_sq_gaussian _ hS hα]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, prod_mul_distrib, ← Real.exp_sum,
    prod_const, card_univ, Fintype.card_fin]
  congr 2
  · have := Real.sq_sqrt hD0.le
    rw [inv_pow, one_div, show (√(1 + 2 * α * (S : ℝ))) ^ 4 = ((√(1 + 2 * α * (S : ℝ))) ^ 2) ^ 2 by ring, this]
  · rw [normSq4, sum_neg_distrib, mul_sum, sum_div]

/-- `Q⁻¹ = ∫₀^∞ e^{-αQ} dα`, also for `Q = 0`. -/
lemma inv_eq_lintegral_exp {Q : ℝ} (hQ : 0 ≤ Q) :
    (ENNReal.ofReal Q)⁻¹ = ∫⁻ α in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-α * Q)) := by
  rcases hQ.eq_or_lt with rfl | h
  · simp
  · have hi : IntegrableOn (fun α : ℝ => Real.exp (-Q * α)) (Set.Ioi 0) := integrableOn_exp_mul_Ioi (by linarith) 0
    have h1 : ∀ α : ℝ, Real.exp (-α * Q) = Real.exp (-Q * α) := fun α => by ring_nf
    simp only [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => (Real.exp_pos _).le),
      integral_exp_mul_Ioi (by linarith) 0, ← ENNReal.ofReal_inv_of_pos h]
    congr 1
    simp

/-- The remaining one-dimensional integral. -/
lemma lintegral_laplace {S Q : ℝ} (hS : 0 < S) (hQ : 0 < Q) :
    ∫⁻ α in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + 2 * α * S) ^ 2 * Real.exp (-(α * Q / (1 + 2 * α * S))))
      = ENNReal.ofReal (1 / Q * (1 - Real.exp (-(Q / (2 * S))))) := by
  let G : ℝ → ℝ := fun α => -(1 / Q) * Real.exp (-(α * Q / (1 + 2 * α * S)))
  have hG : ∀ α ∈ Set.Ici (0 : ℝ), HasDerivAt G
      (1 / (1 + 2 * α * S) ^ 2 * Real.exp (-(α * Q / (1 + 2 * α * S)))) α := by
    intro α hα
    have hα' : (0 : ℝ) ≤ α := hα
    have hD : 1 + 2 * α * S ≠ 0 := by positivity
    have h1 : HasDerivAt (fun α : ℝ => 1 + 2 * α * S) (2 * S) α := by
      have := (((hasDerivAt_id α).const_mul 2).mul_const S).const_add 1
      simpa using this
    have h2 : HasDerivAt (fun α : ℝ => α * Q) Q α := by simpa using (hasDerivAt_id α).mul_const Q
    convert ((h2.div h1 hD).neg.exp).const_mul (-(1 / Q)) using 1
    simp only [Pi.neg_apply, Pi.div_apply]
    field_simp
    ring
  have hlim : Tendsto G atTop (𝓝 (-(1 / Q) * Real.exp (-(Q / (2 * S))))) := by
    have h1 : Tendsto (fun α : ℝ => Q / (α⁻¹ + 2 * S)) atTop (𝓝 (Q / (0 + 2 * S))) :=
      tendsto_const_nhds.div (tendsto_inv_atTop_zero.add_const _) (by positivity)
    rw [zero_add] at h1
    refine ((Real.continuous_exp.tendsto _).comp h1.neg).const_mul (-(1 / Q)) |>.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with α hα
    simp only [G, Function.comp_apply]
    congr 3
    field_simp
  have nn : ∀ α ∈ Set.Ioi (0 : ℝ),
      0 ≤ 1 / (1 + 2 * α * S) ^ 2 * Real.exp (-(α * Q / (1 + 2 * α * S))) := fun α _ => by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hG nn hlim)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall nn)), integral_Ioi_of_hasDerivAt_of_nonneg' hG nn hlim]
  congr 1
  simp only [G, zero_mul, zero_div, neg_zero, Real.exp_zero]
  ring

/-- **The mean of the reciprocal square of a normal vector in dimension four**:
`E |b + N|⁻² = |b|⁻² (1 - exp (-|b|² / (2S)))` if `N` is centred with covariance `S · 1`. -/
theorem gauss4_inv_normSq {b : Fin 4 → ℝ} (hb : b ≠ 0) {S : ℝ≥0} (hS : 0 < S) :
    ∫⁻ v, (ENNReal.ofReal (normSq4 (b + v)))⁻¹ ∂(gauss4 S)
      = ENNReal.ofReal (1 / normSq4 b * (1 - Real.exp (-(normSq4 b / (2 * S))))) := by
  have hQ : 0 < normSq4 b := by
    refine (normSq4_nonneg b).lt_of_ne fun h => hb ?_
    funext i
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (b i)).1 h.symm i (mem_univ i)
    simpa using this
  have hS' : (0 : ℝ) < S := hS
  simp only [inv_eq_lintegral_exp (normSq4_nonneg _)]
  rw [lintegral_lintegral_swap]
  · rw [← lintegral_laplace hS' hQ]
    refine setLIntegral_congr_fun measurableSet_Ioi fun α hα => ?_
    exact lintegral_exp_neg_normSq4 b hS (le_of_lt hα)
  · have := measurable_normSq4
    refine Measurable.aemeasurable ?_
    have h1 : Measurable fun p : (Fin 4 → ℝ) × ℝ => normSq4 (b + p.1) :=
      this.comp (measurable_const.add measurable_fst)
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_snd.neg.mul h1))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A process with the increments of a Brownian motion in `ℝ⁴`, with respect to a filtration. The paths
are not assumed to be continuous. -/
structure IsBrownian4 (𝓕 : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin 4 → ℝ) (P : Measure Ω) : Prop where
  adapted : ∀ t, Measurable[𝓕 t] (B t)
  zero : ∀ᵐ ω ∂P, B 0 ω = 0
  law : ∀ s t, s ≤ t → HasLaw (fun ω => B t ω - B s ω) (gauss4 (t - s)) P
  indep : ∀ s t, s ≤ t → Indep (𝓕 s) (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) P

variable {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin 4 → ℝ} {P : Measure Ω} {b : Fin 4 → ℝ}

namespace IsBrownian4

lemma measurable (hB : IsBrownian4 𝓕 B P) (t : ℝ≥0) : Measurable (B t) :=
  (hB.adapted t).mono (𝓕.le t) le_rfl

/-- The mean of `|b + B_t|⁻²`. -/
theorem lintegral_inv (hB : IsBrownian4 𝓕 B P) (hb : b ≠ 0) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ ω, (ENNReal.ofReal (normSq4 (b + B t ω)))⁻¹ ∂P
      = ENNReal.ofReal (1 / normSq4 b * (1 - Real.exp (-(normSq4 b / (2 * t))))) := by
  have hm : Measurable fun v => (ENNReal.ofReal (normSq4 (b + v)))⁻¹ :=
    (ENNReal.measurable_ofReal.comp (measurable_normSq4.comp (measurable_const.add measurable_id))).inv
  have hl := hB.law 0 t zero_le
  rw [tsub_zero] at hl
  rw [← gauss4_inv_normSq hb ht, ← hl.map_eq, lintegral_map' hm.aemeasurable hl.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hB.zero] with ω hω
  rw [hω, sub_zero]

/-- A fixed time is almost surely not a passage time through the origin. -/
lemma normSq4_pos (hB : IsBrownian4 𝓕 B P) (hb : b ≠ 0) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, 0 < normSq4 (b + B t ω) := by
  rcases eq_or_ne t 0 with rfl | ht
  · filter_upwards [hB.zero] with ω hω
    rw [hω, add_zero]
    refine (normSq4_nonneg b).lt_of_ne fun h => hb ?_
    funext i
    have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (b i)).1 h.symm i (mem_univ i)
    simpa using this
  · have hm : Measurable fun ω => (ENNReal.ofReal (normSq4 (b + B t ω)))⁻¹ :=
      (ENNReal.measurable_ofReal.comp (measurable_normSq4.comp (measurable_const.add (hB.measurable t)))).inv
    have h := ae_lt_top (μ := P) hm (by
      rw [hB.lintegral_inv hb (pos_iff_ne_zero.2 ht)]; exact ENNReal.ofReal_ne_top)
    filter_upwards [h] with ω hω
    by_contra hcon
    rw [ENNReal.ofReal_eq_zero.2 (not_lt.1 hcon), ENNReal.inv_zero] at hω
    exact lt_irrefl _ hω

/-- One step of length `δ`, restricted to an event of the past on which `|b + B_s|² > ρ`: the defect of
the martingale property is at most `ρ⁻¹ e^{-ρ/(2δ)}`. -/
lemma past_step [IsProbabilityMeasure P] (hB : IsBrownian4 𝓕 B P) {s δ : ℝ≥0} (hδ : 0 < δ) {ρ : ℝ}
    (hρ : 0 < ρ) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) (hAρ : ∀ ω ∈ A, ρ < normSq4 (b + B s ω)) :
    ∫⁻ ω in A, (ENNReal.ofReal (normSq4 (b + B s ω)))⁻¹ ∂P
      ≤ ∫⁻ ω in A, (ENNReal.ofReal (normSq4 (b + B (s + δ) ω)))⁻¹ ∂P
        + ENNReal.ofReal (1 / ρ * Real.exp (-(ρ / (2 * δ)))) := by
  have hA' : MeasurableSet A := 𝓕.le s _ hA
  let inc : Ω → Fin 4 → ℝ := fun ω => B (s + δ) ω - B s ω
  have hinc : Measurable inc := (hB.measurable _).sub (hB.measurable _)
  -- the pair formed by the past and the increment
  let pst : Ω → Prop × (Fin 4 → ℝ) := fun ω => (ω ∈ A, B s ω)
  have hpst : Measurable[𝓕 s] pst := (@measurable_mem Ω A (𝓕 s)).2 hA |>.prodMk (hB.adapted s)
  have hpst' : Measurable pst := hpst.mono (𝓕.le s) le_rfl
  have hind : IndepFun pst inc P := indep_of_indep_of_le_left (hB.indep s (s + δ) le_self_add) hpst.comap_le
  have hlaw : P.map inc = gauss4 δ := by
    have := (hB.law s (s + δ) le_self_add).map_eq
    rwa [add_tsub_cancel_left] at this
  classical
  let g : (Prop × (Fin 4 → ℝ)) × (Fin 4 → ℝ) → ℝ≥0∞ := fun q =>
    if q.1.1 then (ENNReal.ofReal (normSq4 (b + q.1.2 + q.2)))⁻¹ else 0
  have hg : Measurable g := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_setOfPred.2 (measurable_fst.comp measurable_fst)
    · exact (ENNReal.measurable_ofReal.comp (measurable_normSq4.comp
        ((measurable_const.add (measurable_snd.comp measurable_fst)).add measurable_snd))).inv
  have h1 : ∫⁻ ω in A, (ENNReal.ofReal (normSq4 (b + B (s + δ) ω)))⁻¹ ∂P
      = ∫⁻ ω, ∫⁻ v, g (pst ω, v) ∂(gauss4 δ) ∂P := by
    rw [← lintegral_indicator hA']
    have e : ∀ ω, A.indicator (fun ω => (ENNReal.ofReal (normSq4 (b + B (s + δ) ω)))⁻¹) ω
        = g (pst ω, inc ω) := by
      intro ω
      by_cases hω : ω ∈ A
      · have h : b + B s ω + (B (s + δ) ω - B s ω) = b + B (s + δ) ω := by abel
        simp [g, pst, inc, hω, h]
      · simp [g, pst, hω]
    simp only [e]
    rw [← lintegral_map (f := g) (g := fun ω => (pst ω, inc ω)) hg (hpst'.prodMk hinc),
      (indepFun_iff_map_prod_eq_prod_map_map hpst'.aemeasurable hinc.aemeasurable).1 hind, hlaw,
      lintegral_prod _ hg.aemeasurable, lintegral_map hg.lintegral_prod_right' hpst']
  rw [h1, ← lintegral_indicator hA']
  calc ∫⁻ ω, A.indicator (fun ω => (ENNReal.ofReal (normSq4 (b + B s ω)))⁻¹) ω ∂P
      ≤ ∫⁻ ω, (∫⁻ v, g (pst ω, v) ∂(gauss4 δ) + ENNReal.ofReal (1 / ρ * Real.exp (-(ρ / (2 * δ))))) ∂P := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ A
        · have hq := hAρ ω hω
          have hq0 : 0 < normSq4 (b + B s ω) := hρ.trans hq
          have hne : b + B s ω ≠ 0 := by
            intro h; rw [h] at hq0; simp [normSq4] at hq0
          have e : ∫⁻ v, g (pst ω, v) ∂(gauss4 δ)
              = ENNReal.ofReal (1 / normSq4 (b + B s ω) * (1 - Real.exp (-(normSq4 (b + B s ω) / (2 * δ))))) := by
            rw [← gauss4_inv_normSq hne hδ]
            simp [g, pst, hω]
          have hexp : Real.exp (-(normSq4 (b + B s ω) / (2 * δ))) ≤ 1 := by
            rw [Real.exp_le_one_iff, neg_nonpos]; positivity
          rw [Set.indicator_of_mem hω, e, ← ENNReal.ofReal_add
            (mul_nonneg (by positivity) (by linarith)) (by positivity), ← ENNReal.ofReal_inv_of_pos hq0]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : 1 / normSq4 (b + B s ω) * Real.exp (-(normSq4 (b + B s ω) / (2 * δ)))
              ≤ 1 / ρ * Real.exp (-(ρ / (2 * δ))) := by
            have h3 := hq.le
            gcongr
          rw [← one_div]
          linarith
        · rw [Set.indicator_of_notMem hω]; exact zero_le
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- **The supremum of `|b + B_s|⁻²` is not integrable**, over any set of times which contains, for every
`n`, the multiples of `S / n` up to `S`. -/
theorem lintegral_iSup_inv [IsProbabilityMeasure P] (hB : IsBrownian4 𝓕 B P) (hb : b ≠ 0) {S : ℝ≥0}
    (hS : 0 < S) :
    ∫⁻ ω, ⨆ (s : ℝ≥0) (_ : s ≤ S), ENNReal.ofReal (1 / normSq4 (b + B s ω)) ∂P = ⊤ := by
  by_contra hfin
  let t : ℕ → ℕ → ℝ≥0 := fun n k => k * (S / n)
  let Z : Ω → ℝ≥0∞ := fun ω => ⨆ q : {q : ℕ × ℕ // t q.1 q.2 ≤ S},
    ENNReal.ofReal (1 / normSq4 (b + B (t q.1.1 q.1.2) ω))
  have mQ : ∀ s, Measurable fun ω => normSq4 (b + B s ω) := fun s =>
    measurable_normSq4.comp (measurable_const.add (hB.measurable s))
  have mZ : Measurable Z := Measurable.iSup fun q => by have := mQ (t q.1.1 q.1.2); fun_prop
  have hZ : ∫⁻ ω, Z ω ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun ω => iSup_le fun q => ?_)
    exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ S) => ENNReal.ofReal (1 / normSq4 (b + B s ω))) _ q.2
  have hQb : 0 < normSq4 b := by
    obtain ⟨ω, h1, h2⟩ := ((hB.normSq4_pos hb 0).and hB.zero).exists
    rwa [h2, add_zero] at h1
  have hS' : (0 : ℝ) < S := hS
  -- the estimate for a grid
  have grid : ∀ ρ : ℝ, 0 < ρ → ρ < normSq4 b → ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (1 / normSq4 b) ≤ ENNReal.ofReal (1 / normSq4 b * (1 - Real.exp (-(normSq4 b / (2 * S)))))
        + ∫⁻ ω in {ω | ENNReal.ofReal (1 / ρ) ≤ Z ω}, Z ω ∂P
        + ENNReal.ofReal (n * (1 / ρ * Real.exp (-(ρ / (2 * S) * n)))) := by
    intro ρ hρ hρb n hn
    have hn' : (0 : ℝ≥0) < n := by exact_mod_cast hn
    have tle : ∀ k ≤ n, t n k ≤ S := by
      intro k hk
      calc t n k ≤ n * (S / n) := by simp only [t]; gcongr
        _ = S := by field_simp
    have tn : t n n = S := by simp only [t]; field_simp
    have tsucc : ∀ k, t n (k + 1) = t n k + S / n := fun k => by simp only [t]; push_cast; ring
    have tmono : Monotone (t n) := fun j k h => by simp only [t]; gcongr
    let A : ℕ → Set Ω := fun k => {ω | ∀ j ≤ k, ρ < normSq4 (b + B (t n j) ω)}
    have mA : ∀ k, MeasurableSet[𝓕 (t n k)] (A k) := by
      intro k
      have e : A k = ⋂ j, ⋂ (_ : j ≤ k), {ω | ρ < normSq4 (b + B (t n j) ω)} := by ext; simp [A]
      rw [e]
      refine @MeasurableSet.iInter _ _ (𝓕 (t n k)) _ _ fun j =>
        @MeasurableSet.iInter _ _ (𝓕 (t n k)) _ _ fun hj => ?_
      have h1 : Measurable[𝓕 (t n k)] (B (t n j)) := (hB.adapted _).mono (𝓕.mono (tmono hj)) le_rfl
      exact (measurable_normSq4.comp (measurable_const.add measurable_id)).comp h1 measurableSet_Ioi
    have mA' : ∀ k, MeasurableSet (A k) := fun k => 𝓕.le _ _ (mA k)
    have mS : MeasurableSet {ω | ENNReal.ofReal (1 / ρ) ≤ Z ω} := measurableSet_le measurable_const mZ
    set S0 := {ω | ENNReal.ofReal (1 / ρ) ≤ Z ω}
    set ε := ENNReal.ofReal (1 / ρ * Real.exp (-(ρ / (2 * (S / n : ℝ≥0))))) with hε
    let I : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω in A k, (ENNReal.ofReal (normSq4 (b + B (t n k) ω)))⁻¹ ∂P
    have ind : ∀ k ≤ n, ENNReal.ofReal (1 / normSq4 b) ≤ I k + ∫⁻ ω in (A k)ᶜ ∩ S0, Z ω ∂P + k * ε := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : ∀ᵐ ω ∂P, ω ∈ A 0 ∧ normSq4 (b + B (t n 0) ω) = normSq4 b := by
          filter_upwards [hB.zero] with ω hω
          have e : normSq4 (b + B (t n 0) ω) = normSq4 b := by simp [t, hω]
          refine ⟨fun j hj => ?_, e⟩
          rw [Nat.le_zero.1 hj, e]; exact hρb
        have h1 : I 0 = ENNReal.ofReal (1 / normSq4 b) := by
          simp only [I]
          rw [setLIntegral_congr (ae_eq_univ.2 ?_ : A 0 =ᵐ[P] Set.univ), setLIntegral_univ,
            lintegral_congr_ae (g := fun _ => ENNReal.ofReal (1 / normSq4 b)), lintegral_const, measure_univ,
            mul_one]
          · filter_upwards [h0] with ω hω
            rw [hω.2, ← ENNReal.ofReal_inv_of_pos hQb, one_div]
          · exact ae_iff.1 (h0.mono fun ω hω => hω.1)
        rw [h1, add_assoc]; exact le_self_add
      | succ k ih =>
        intro hk
        have hAρ : ∀ ω ∈ A k, ρ < normSq4 (b + B (t n k) ω) := fun ω hω => hω k le_rfl
        have h1 := hB.past_step (b := b) (div_pos hS hn') hρ (mA k) hAρ
        rw [← tsucc] at h1
        -- splitting according to the next point
        have hsub : A (k + 1) ⊆ A k := fun ω hω j hj => hω j (by omega)
        have h2 : ∫⁻ ω in A k, (ENNReal.ofReal (normSq4 (b + B (t n (k + 1)) ω)))⁻¹ ∂P
            ≤ I (k + 1) + ∫⁻ ω in (A k \ A (k + 1)) ∩ S0, Z ω ∂P := by
          rw [← lintegral_inter_add_sdiff _ (A k) (mA' (k + 1)), Set.inter_eq_self_of_subset_right hsub]
          refine add_le_add le_rfl ?_
          rw [← lintegral_indicator ((mA' k).diff (mA' (k + 1))),
            ← lintegral_indicator (((mA' k).diff (mA' (k + 1))).inter mS)]
          refine lintegral_mono_ae ?_
          filter_upwards [hB.normSq4_pos hb (t n (k + 1))] with ω hpos
          by_cases hω : ω ∈ A k \ A (k + 1)
          · have hle : normSq4 (b + B (t n (k + 1)) ω) ≤ ρ := by
              by_contra hcon
              refine hω.2 fun j hj => ?_
              rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
              · exact hω.1 j (by omega)
              · rw [show j = k + 1 by omega]; exact not_le.1 hcon
            have hzle : ENNReal.ofReal (1 / normSq4 (b + B (t n (k + 1)) ω)) ≤ Z ω :=
              le_iSup (fun q : {q : ℕ × ℕ // t q.1 q.2 ≤ S} =>
                ENNReal.ofReal (1 / normSq4 (b + B (t q.1.1 q.1.2) ω))) ⟨(n, k + 1), tle _ hk⟩
            have hS0 : ω ∈ S0 := by
              refine le_trans (ENNReal.ofReal_le_ofReal ?_) hzle
              gcongr
            rw [Set.indicator_of_mem hω, Set.indicator_of_mem (show ω ∈ (A k \ A (k + 1)) ∩ S0 from ⟨hω, hS0⟩), ← ENNReal.ofReal_inv_of_pos hpos,
              ← one_div]
            exact hzle
          · rw [Set.indicator_of_notMem hω]; exact zero_le
        have h3 : ∫⁻ ω in (A k \ A (k + 1)) ∩ S0, Z ω ∂P + ∫⁻ ω in (A k)ᶜ ∩ S0, Z ω ∂P
            = ∫⁻ ω in (A (k + 1))ᶜ ∩ S0, Z ω ∂P := by
          rw [← lintegral_union ((mA' k).compl.inter mS)]
          · congr 2
            ext ω
            have := @hsub ω
            simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]
            tauto
          · refine Set.disjoint_left.2 fun ω h h' => h'.1 h.1.1
        calc ENNReal.ofReal (1 / normSq4 b) ≤ I k + ∫⁻ ω in (A k)ᶜ ∩ S0, Z ω ∂P + k * ε := ih (by omega)
          _ ≤ (I (k + 1) + ∫⁻ ω in (A k \ A (k + 1)) ∩ S0, Z ω ∂P + ε)
              + ∫⁻ ω in (A k)ᶜ ∩ S0, Z ω ∂P + k * ε := by
              gcongr
              exact h1.trans (add_le_add h2 le_rfl)
          _ = I (k + 1) + (∫⁻ ω in (A k \ A (k + 1)) ∩ S0, Z ω ∂P + ∫⁻ ω in (A k)ᶜ ∩ S0, Z ω ∂P)
              + (k + 1 : ℕ) * ε := by push_cast; ring
          _ = _ := by rw [h3]
    refine (ind n le_rfl).trans ?_
    refine add_le_add (add_le_add ?_ ?_) (le_of_eq ?_)
    · rw [← hB.lintegral_inv hb hS]
      simp only [I, tn]
      exact setLIntegral_le_lintegral _ _
    · exact lintegral_mono_set Set.inter_subset_right
    · rw [hε, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 4
      rw [NNReal.coe_div, NNReal.coe_natCast]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
  -- the grid becomes fine
  have lim1 : ∀ ρ : ℝ, 0 < ρ → ρ < normSq4 b →
      ENNReal.ofReal (1 / normSq4 b) ≤ ENNReal.ofReal (1 / normSq4 b * (1 - Real.exp (-(normSq4 b / (2 * S)))))
        + ∫⁻ ω in {ω | ENNReal.ofReal (1 / ρ) ≤ Z ω}, Z ω ∂P := by
    intro ρ hρ hρb
    have hc : 0 < ρ / (2 * S) := by positivity
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (1 / ρ * Real.exp (-(ρ / (2 * S) * n)))) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
      have h3 := h2.const_mul (1 / ρ * (ρ / (2 * S))⁻¹)
      rw [mul_zero] at h3
      refine h3.congr fun n => ?_
      simp only [Function.comp_apply, pow_one]
      field_simp
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    have h3 := h2.const_add (ENNReal.ofReal (1 / normSq4 b * (1 - Real.exp (-(normSq4 b / (2 * S)))))
        + ∫⁻ ω in {ω | ENNReal.ofReal (1 / ρ) ≤ Z ω}, Z ω ∂P)
    rw [add_zero] at h3
    refine ge_of_tendsto h3 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn using grid ρ hρ hρb n hn
  -- the level tends to zero
  have lim2 : Tendsto (fun j : ℕ => ∫⁻ ω in {ω | ENNReal.ofReal (1 / (normSq4 b / (j + 2))) ≤ Z ω}, Z ω ∂P)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => P {ω | ENNReal.ofReal (1 / (normSq4 b / (j + 2))) ≤ Z ω}) atTop (𝓝 0) := by
      have h2 : ∀ j : ℕ, P {ω | ENNReal.ofReal (1 / (normSq4 b / (j + 2))) ≤ Z ω}
          ≤ (∫⁻ ω, Z ω ∂P) / ENNReal.ofReal (1 / (normSq4 b / (j + 2))) := fun j =>
        meas_ge_le_lintegral_div mZ.aemeasurable
          (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity) ENNReal.ofReal_ne_top
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) h2
      have h3 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / (normSq4 b / (j + 2)))) atTop (𝓝 ⊤) := by
        refine ENNReal.tendsto_ofReal_atTop.comp ?_
        have : (fun j : ℕ => 1 / (normSq4 b / ((j : ℝ) + 2))) = fun j : ℕ => 1 / normSq4 b * ((j : ℝ) + 2) := by
          funext j; field_simp
        rw [this]
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
      have := ENNReal.Tendsto.const_div h3 (a := ∫⁻ ω, Z ω ∂P) (Or.inr hZ)
      simpa using this
    exact tendsto_setLIntegral_zero hZ h1
  have h1 : ENNReal.ofReal (1 / normSq4 b)
      ≤ ENNReal.ofReal (1 / normSq4 b * (1 - Real.exp (-(normSq4 b / (2 * S))))) := by
    have h2 := lim2.const_add (ENNReal.ofReal (1 / normSq4 b * (1 - Real.exp (-(normSq4 b / (2 * S))))))
    rw [add_zero] at h2
    refine ge_of_tendsto' h2 fun j => lim1 _ (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have h2 : 1 / normSq4 b * (1 - Real.exp (-(normSq4 b / (2 * S)))) < 1 / normSq4 b := by
    refine mul_lt_of_lt_one_right (by positivity) ?_
    linarith [Real.exp_pos (-(normSq4 b / (2 * S)))]
  exact absurd ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h2) (not_lt.2 h1)

end IsBrownian4

/-- The process `e^t / |b + B_{e^{2t} - 1}|`. -/
noncomputable def reciprocalRadial (b : Fin 4 → ℝ) (B : ℝ≥0 → Ω → Fin 4 → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp t / √(normSq4 (b + B (Real.exp (2 * t) - 1).toNNReal ω))

lemma reciprocalRadial_sq (b : Fin 4 → ℝ) (B : ℝ≥0 → Ω → Fin 4 → ℝ) (t : ℝ≥0) (ω : Ω) :
    reciprocalRadial b B t ω ^ 2
      = Real.exp (2 * t) * (1 / normSq4 (b + B (Real.exp (2 * t) - 1).toNNReal ω)) := by
  rw [reciprocalRadial, div_pow, Real.sq_sqrt (normSq4_nonneg _), ← Real.exp_nat_mul]
  push_cast; ring

/-- The second moment of `e^t / |b + B_{e^{2t} - 1}|` is finite and explicit. -/
theorem reciprocalRadial_second_moment (hB : IsBrownian4 𝓕 B P) (hb : b ≠ 0) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ ω, ENNReal.ofReal (reciprocalRadial b B t ω ^ 2) ∂P = ENNReal.ofReal (Real.exp (2 * t)
      * (1 / normSq4 b * (1 - Real.exp (-(normSq4 b / (2 * (Real.exp (2 * t) - 1))))))) := by
  have ht' : (0 : ℝ) < t := ht
  have h1 : 0 < Real.exp (2 * t) - 1 := by
    have := Real.add_one_lt_exp (x := 2 * (t : ℝ)) (by positivity); linarith
  have h2 := hB.lintegral_inv hb (t := (Real.exp (2 * t) - 1).toNNReal) (Real.toNNReal_pos.2 h1)
  rw [Real.coe_toNNReal _ h1.le] at h2
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hB.normSq4_pos hb (Real.exp (2 * t) - 1).toNNReal] with ω hω
  rw [reciprocalRadial_sq, ENNReal.ofReal_mul (Real.exp_pos _).le, one_div, ENNReal.ofReal_inv_of_pos hω]

/-- The supremum of the squares of `e^t / |b + B_{e^{2t} - 1}|` over `[0, T]` is not integrable. -/
theorem reciprocalRadial_iSup [IsProbabilityMeasure P] (hB : IsBrownian4 𝓕 B P) (hb : b ≠ 0) {T : ℝ≥0}
    (hT : 0 < T) :
    ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (reciprocalRadial b B t ω ^ 2) ∂P = ⊤ := by
  have hT' : (0 : ℝ) < T := hT
  have h1 : 0 < Real.exp (2 * T) - 1 := by
    have := Real.add_one_lt_exp (x := 2 * (T : ℝ)) (by positivity); linarith
  refine top_unique ?_
  rw [← hB.lintegral_iSup_inv hb (S := (Real.exp (2 * T) - 1).toNNReal) (Real.toNNReal_pos.2 h1)]
  refine lintegral_mono fun ω => iSup₂_le fun s hs => ?_
  -- the time `t` with `e^{2t} - 1 = s`
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  have hs' : (s : ℝ) ≤ Real.exp (2 * T) - 1 := (Real.le_toNNReal_iff_coe_le h1.le).1 hs
  have hlog : 0 ≤ Real.log (1 + s) / 2 := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  let t : ℝ≥0 := ⟨Real.log (1 + s) / 2, hlog⟩
  have et : Real.exp (2 * (t : ℝ)) = 1 + s := by
    change Real.exp (2 * (Real.log (1 + s) / 2)) = 1 + s
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log (by linarith)]
  have ht : t ≤ T := by
    have : Real.exp (2 * (t : ℝ)) ≤ Real.exp (2 * T) := by rw [et]; linarith
    have := Real.exp_le_exp.1 this
    exact NNReal.coe_le_coe.1 (by linarith)
  refine le_trans ?_ (le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ≤ T) =>
    ENNReal.ofReal (reciprocalRadial b B t ω ^ 2)) t ht)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [reciprocalRadial_sq, et, show (1 : ℝ) + s - 1 = s by ring, Real.toNNReal_coe]
  refine le_mul_of_one_le_left ?_ (by linarith)
  have := normSq4_nonneg (b + B s ω)
  positivity

end ConicalMedianAndCriticalBlowup
