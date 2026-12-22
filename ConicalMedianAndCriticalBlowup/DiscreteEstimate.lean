import ConicalMedianAndCriticalBlowup.TestFunction

/-! # The estimate along a finite grid -/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace ConicalMedianAndCriticalBlowup

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The third absolute moment of the standard normal law. -/
noncomputable def thirdMoment : ℝ := ∫ z, |z| ^ 3 ∂(gaussianReal 0 1)

lemma thirdMoment_nonneg : 0 ≤ thirdMoment := integral_nonneg fun z => by positivity

lemma integrable_abs_pow_gaussian (v : ℝ≥0) (n : ℕ) :
    Integrable (fun z : ℝ => |z| ^ n) (gaussianReal 0 v) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := v) (n : ℝ≥0)).integrable_norm_pow'
  simpa using this

section Moments

variable {P : Measure Ω} {w : Ω → ℝ} {δ : ℝ≥0}

lemma integrable_abs_pow (hw : HasLaw w (gaussianReal 0 δ) P) (n : ℕ) :
    Integrable (fun ω => |w ω| ^ n) P := by
  have h := integrable_abs_pow_gaussian δ n
  rw [← hw.map_eq] at h
  exact h.comp_aemeasurable hw.aemeasurable

lemma integral_eq_zero' (hw : HasLaw w (gaussianReal 0 δ) P) : ∫ ω, w ω ∂P = 0 := by
  rw [hw.integral_eq, integral_id_gaussianReal]

lemma integral_sq (hw : HasLaw w (gaussianReal 0 δ) P) : ∫ ω, w ω ^ 2 ∂P = δ := by
  have h := variance_id_gaussianReal (μ := 0) (v := δ)
  rw [variance_eq_integral aemeasurable_id] at h
  simp only [id, integral_id_gaussianReal, sub_zero] at h
  rw [← h, ← hw.map_eq, integral_map hw.aemeasurable (by fun_prop)]

lemma integral_abs_cube (hw : HasLaw w (gaussianReal 0 δ) P) :
    ∫ ω, |w ω| ^ 3 ∂P = thirdMoment * (√δ * δ) := by
  have h1 : (gaussianReal 0 1).map (fun z => √(δ : ℝ) * z) = gaussianReal 0 δ := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  calc ∫ ω, |w ω| ^ 3 ∂P = ∫ z, |z| ^ 3 ∂(gaussianReal 0 δ) := by
        rw [← hw.map_eq, integral_map hw.aemeasurable (by fun_prop)]
    _ = ∫ z, |√(δ : ℝ) * z| ^ 3 ∂(gaussianReal 0 1) := by
        rw [← h1, integral_map (by fun_prop) (by fun_prop)]
    _ = thirdMoment * (√δ * δ) := by
        rw [thirdMoment, ← integral_mul_const]
        congr 1; ext z
        have h := Real.sq_sqrt δ.coe_nonneg
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        linear_combination |z| ^ 3 * √(δ : ℝ) * h

end Moments

/-- The data along a grid of `n` steps of length `δ`: a positive adapted sequence `X` with
`X (k+1) ≤ X k + 3δ / X k + √2 w k + e k`, where `w k` is centred Gaussian with variance `δ` and
independent of the past, `X k ^ (-2) ≤ z` with an integrable `z`, and `e k ≤ 3 δ √z`. -/
structure GridData (P : Measure Ω) (n : ℕ) (δ : ℝ≥0) (a : ℝ) (𝓖 : ℕ → MeasurableSpace Ω)
    (X w e : ℕ → Ω → ℝ) (z : Ω → ℝ) : Prop where
  le : ∀ k, 𝓖 k ≤ mΩ
  meas : ∀ j k, j ≤ k → Measurable[𝓖 k] (X j)
  law : ∀ k, HasLaw (w k) (gaussianReal 0 δ) P
  indep : ∀ k, Indep (𝓖 k) (MeasurableSpace.comap (w k) inferInstance) P
  measw : ∀ k, Measurable (w k)
  mease : ∀ k, Measurable (e k)
  start : ∀ᵐ ω ∂P, X 0 ω = a
  pos : ∀ᵐ ω ∂P, ∀ k ≤ n, 0 < X k ω
  intz : Integrable z P
  measz : Measurable z
  bound : ∀ᵐ ω ∂P, ∀ k ≤ n, 1 / X k ω ^ 2 ≤ z ω
  step : ∀ᵐ ω ∂P, ∀ k < n, X (k + 1) ω ≤ X k ω + 3 * δ / X k ω + √2 * w k ω + e k ω
  e_nonneg : ∀ k ω, 0 ≤ e k ω
  e_le : ∀ᵐ ω ∂P, ∀ k < n, e k ω ≤ 3 * δ * √(z ω)

variable {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {δ : ℝ≥0} {a : ℝ}
  {𝓖 : ℕ → MeasurableSpace Ω} {X w e : ℕ → Ω → ℝ} {z : Ω → ℝ}

/-- The error in one step. -/
def stepError (δ : ℝ≥0) (w e : Ω → ℝ) (ω : Ω) : ℝ :=
  e ω + |w ω| * δ + |w ω| * e ω + e ω ^ 2 + |w ω| ^ 3 + (δ : ℝ) ^ 3

namespace GridData

lemma z_nonneg (h : GridData P n δ a 𝓖 X w e z) : ∀ᵐ ω ∂P, 0 ≤ z ω := by
  filter_upwards [h.bound] with ω hω
  exact le_trans (by positivity) (hω 0 (Nat.zero_le _))

lemma e_sq_le (h : GridData P n δ a 𝓖 X w e z) {k : ℕ} (hk : k < n) :
    ∀ᵐ ω ∂P, e k ω ^ 2 ≤ 9 * δ ^ 2 * z ω := by
  filter_upwards [h.e_le, h.z_nonneg] with ω h1 h2
  calc e k ω ^ 2 ≤ (3 * δ * √(z ω)) ^ 2 := by
        have := h.e_nonneg k ω
        have := h1 k hk
        gcongr
    _ = 9 * δ ^ 2 * z ω := by rw [mul_pow, Real.sq_sqrt h2]; ring

lemma integrable_e_sq (h : GridData P n δ a 𝓖 X w e z) {k : ℕ} (hk : k < n) :
    Integrable (fun ω => e k ω ^ 2) P := by
  refine (h.intz.const_mul (9 * δ ^ 2)).mono' ((h.mease k).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [h.e_sq_le hk] with ω hω
  rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

lemma integrable_e (h : GridData P n δ a 𝓖 X w e z) {k : ℕ} (hk : k < n) : Integrable (e k) P := by
  refine ((h.integrable_e_sq hk).add (integrable_const 1)).mono' (h.mease k).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h.e_nonneg k ω)]
  show e k ω ≤ e k ω ^ 2 + 1
  nlinarith [sq_nonneg (e k ω - 1)]

/-- The mean of the error in one step. -/
lemma stepError_bound (h : GridData P n δ a 𝓖 X w e z) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {k : ℕ} (hk : k < n) :
    Integrable (stepError δ (w k) (e k)) P ∧ ∫ ω, stepError δ (w k) (e k) ω ∂P
      ≤ ∫ ω, e k ω ∂P + (3 + thirdMoment + 14 * ∫ ω, z ω ∂P) * (√δ * δ) := by
  have hδ' : (0 : ℝ) < δ := hδ
  have hδ1' : (δ : ℝ) ≤ 1 := hδ1
  set s := √(δ : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hδ'
  have hss : s ^ 2 = δ := Real.sq_sqrt hδ'.le
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hδ1'
  have ie := h.integrable_e hk
  have ie2 := h.integrable_e_sq hk
  have i2 := integrable_abs_pow (h.law k) 2
  have i3 := integrable_abs_pow (h.law k) 3
  -- a pointwise majorant
  let M : Ω → ℝ := fun ω => e k ω + (s * δ / 2 + δ / (2 * s) * |w k ω| ^ 2) +
    (s / 2 * |w k ω| ^ 2 + 1 / (2 * s) * (9 * δ ^ 2 * z ω)) + 9 * δ ^ 2 * z ω + |w k ω| ^ 3 + δ ^ 3
  have iM : Integrable M P := by
    refine ((((ie.add ((integrable_const _).add (i2.const_mul _))).add
      ((i2.const_mul _).add ((h.intz.const_mul _).const_mul _))).add (h.intz.const_mul _)).add i3).add
      (integrable_const _)
  have le : ∀ᵐ ω ∂P, stepError δ (w k) (e k) ω ≤ M ω := by
    filter_upwards [h.e_sq_le hk] with ω hω
    have h1 : |w k ω| * δ ≤ s * δ / 2 + δ / (2 * s) * |w k ω| ^ 2 := by
      have : s * δ / 2 + δ / (2 * s) * |w k ω| ^ 2 - |w k ω| * δ = δ / (2 * s) * (s - |w k ω|) ^ 2 := by
        field_simp; ring
      have h2 : 0 ≤ δ / (2 * s) * (s - |w k ω|) ^ 2 := by positivity
      linarith
    have h2 : |w k ω| * e k ω ≤ s / 2 * |w k ω| ^ 2 + 1 / (2 * s) * (9 * δ ^ 2 * z ω) := by
      have : s / 2 * |w k ω| ^ 2 + 1 / (2 * s) * e k ω ^ 2 - |w k ω| * e k ω
          = 1 / (2 * s) * (s * |w k ω| - e k ω) ^ 2 := by field_simp; ring
      have h3 : 0 ≤ 1 / (2 * s) * (s * |w k ω| - e k ω) ^ 2 := by positivity
      have h4 : 1 / (2 * s) * e k ω ^ 2 ≤ 1 / (2 * s) * (9 * δ ^ 2 * z ω) := by gcongr
      linarith
    show e k ω + |w k ω| * δ + |w k ω| * e k ω + e k ω ^ 2 + |w k ω| ^ 3 + (δ : ℝ) ^ 3 ≤ _
    simp only [M]
    linarith
  have mE : Measurable (stepError δ (w k) (e k)) := by
    have := h.measw k
    have := h.mease k
    unfold stepError
    fun_prop
  have nn : ∀ ω, 0 ≤ stepError δ (w k) (e k) ω := fun ω => by
    have := h.e_nonneg k ω
    unfold stepError
    positivity
  refine ⟨iM.mono' mE.aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [le] with ω hω
    rwa [Real.norm_eq_abs, abs_of_nonneg (nn ω)]
  · have hsq : ∫ ω, |w k ω| ^ 2 ∂P = δ := by simpa only [sq_abs] using integral_sq (h.law k)
    have hz : 0 ≤ ∫ ω, z ω ∂P := integral_nonneg_of_ae h.z_nonneg
    have eM : ∫ ω, M ω ∂P = ∫ ω, e k ω ∂P + (s * δ / 2 + δ / (2 * s) * δ) +
        (s / 2 * δ + 1 / (2 * s) * (9 * δ ^ 2 * ∫ ω, z ω ∂P)) + 9 * δ ^ 2 * ∫ ω, z ω ∂P
        + thirdMoment * (s * δ) + δ ^ 3 := by
      set c0 : ℝ := s * δ / 2 + (δ : ℝ) ^ 3
      set c1 : ℝ := δ / (2 * s) + s / 2
      set c2 : ℝ := 1 / (2 * s) * (9 * (δ : ℝ) ^ 2) + 9 * (δ : ℝ) ^ 2
      have eq : ∀ ω, M ω = c0 + (e k ω + (c1 * |w k ω| ^ 2 + (c2 * z ω + |w k ω| ^ 3))) := fun ω => by
        simp only [M, c0, c1, c2]; ring
      have j1 : Integrable (fun ω => c2 * z ω + |w k ω| ^ 3) P := (h.intz.const_mul _).add i3
      have j2 : Integrable (fun ω => c1 * |w k ω| ^ 2 + (c2 * z ω + |w k ω| ^ 3)) P :=
        (i2.const_mul _).add j1
      have j3 : Integrable (fun ω => e k ω + (c1 * |w k ω| ^ 2 + (c2 * z ω + |w k ω| ^ 3))) P := ie.add j2
      simp only [eq]
      rw [integral_add (integrable_const _) j3, integral_add ie j2, integral_add (i2.const_mul _) j1,
        integral_add (h.intz.const_mul _) i3]
      simp only [integral_const_mul, hsq, integral_abs_cube (h.law k), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
      simp only [c0, c1, c2]
      ring
    refine (integral_mono_ae (iM.mono' mE.aestronglyMeasurable ?_) iM le).trans ?_
    · filter_upwards [le] with ω hω
      rwa [Real.norm_eq_abs, abs_of_nonneg (nn ω)]
    rw [eM]
    set I := ∫ ω, z ω ∂P
    have q1 : (δ : ℝ) / (2 * s) * δ = s * δ / 2 := by rw [← hss]; field_simp
    have q2 : 1 / (2 * s) * (9 * (δ : ℝ) ^ 2 * I) = 9 / 2 * I * (s * δ) := by rw [← hss]; field_simp
    have q3 : (δ : ℝ) ^ 2 ≤ s * δ := by
      rw [sq]; refine mul_le_mul_of_nonneg_right ?_ hδ'.le
      rw [← hss]; nlinarith
    have q4 : (δ : ℝ) ^ 3 ≤ s * δ := by
      refine le_trans ?_ q3
      nlinarith [sq_nonneg (δ : ℝ)]
    have q5 : 9 * (δ : ℝ) ^ 2 * I ≤ 9 * I * (s * δ) := by nlinarith
    have q6 : 0 ≤ I * (s * δ) := by positivity
    rw [q1, q2]
    nlinarith

end GridData

open Classical in
/-- The functional which is followed along the grid: the discounted value of `U` as long as all the
earlier values are larger than `r`, and `z 1_{z ≥ r⁻²}` afterwards. -/
noncomputable def follow (μ r : ℝ) (δ : ℝ≥0) (X : ℕ → Ω → ℝ) (z : Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  if ∀ j ≤ m, r < X j ω then ((1 + μ ^ 2 * δ) ^ m)⁻¹ * U μ (X m ω)
  else if 1 / r ^ 2 ≤ z ω then z ω else 0

lemma measurable_U (μ : ℝ) : Measurable (U μ) := by unfold U; fun_prop
lemma measurable_U1 (μ : ℝ) : Measurable (U1 μ) := by unfold U1; fun_prop
lemma measurable_U2 (μ : ℝ) : Measurable (U2 μ) := by unfold U2; fun_prop

namespace GridData

lemma measurableSet_alive (h : GridData P n δ a 𝓖 X w e z) (r : ℝ) (m : ℕ) :
    MeasurableSet[𝓖 m] {ω | ∀ j ≤ m, r < X j ω} := by
  have : {ω | ∀ j ≤ m, r < X j ω} = ⋂ j, ⋂ (_ : j ≤ m), {ω | r < X j ω} := by ext; simp
  rw [this]
  refine @MeasurableSet.iInter _ _ (𝓖 m) _ _ fun j => @MeasurableSet.iInter _ _ (𝓖 m) _ _ fun hj => ?_
  exact h.meas j m hj measurableSet_Ioi

lemma measurable_follow (h : GridData P n δ a 𝓖 X w e z) (μ r : ℝ) (m : ℕ) :
    Measurable (follow μ r δ X z m) := by
  classical
  refine Measurable.ite (h.le m _ (h.measurableSet_alive r m)) ?_ ?_
  · exact measurable_const.mul ((measurable_U μ).comp ((h.meas m m le_rfl).mono (h.le m) le_rfl))
  · exact Measurable.ite (measurableSet_le measurable_const h.measz) h.measz measurable_const

lemma follow_bound (h : GridData P n δ a 𝓖 X w e z) {μ : ℝ} (hμ : 0 ≤ μ) (r : ℝ) {m : ℕ} (hm : m ≤ n) :
    ∀ᵐ ω ∂P, 0 ≤ follow μ r δ X z m ω ∧ follow μ r δ X z m ω ≤ z ω := by
  filter_upwards [h.pos, h.bound, h.z_nonneg] with ω h1 h2 h3
  have hD : 1 ≤ (1 + μ ^ 2 * (δ : ℝ)) ^ m := one_le_pow₀ (by have := δ.coe_nonneg; nlinarith [sq_nonneg μ, mul_nonneg (sq_nonneg μ) this])
  have hU := U_pos μ (h1 m hm)
  unfold follow
  split_ifs
  · refine ⟨by positivity, ?_⟩
    calc _ ≤ 1 * U μ (X m ω) := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hD) hU.le
      _ ≤ z ω := by rw [one_mul]; exact (U_le hμ (h1 m hm)).trans (h2 m hm)
  · exact ⟨h3, le_rfl⟩
  · exact ⟨le_rfl, h3⟩

lemma integrable_follow (h : GridData P n δ a 𝓖 X w e z) {μ : ℝ} (hμ : 0 ≤ μ) (r : ℝ) {m : ℕ}
    (hm : m ≤ n) : Integrable (follow μ r δ X z m) P := by
  refine h.intz.mono' (h.measurable_follow μ r m).aestronglyMeasurable ?_
  filter_upwards [h.follow_bound hμ r hm] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2

/-- The product of a bounded function of the past with a centred function of the increment. -/
lemma integral_past_mul (h : GridData P n δ a 𝓖 X w e z) {k : ℕ} {φ : Ω → ℝ} (hφ : Measurable[𝓖 k] φ)
    {K : ℝ} (hK : ∀ ω, |φ ω| ≤ K) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (hi : Integrable (fun ω => ψ (w k ω)) P) (h0 : ∫ ω, ψ (w k ω) ∂P = 0) :
    Integrable (fun ω => φ ω * ψ (w k ω)) P ∧ ∫ ω, φ ω * ψ (w k ω) ∂P = 0 := by
  have hφ' : Measurable φ := hφ.mono (h.le k) le_rfl
  have hind : IndepFun φ (fun ω => ψ (w k ω)) P := by
    have : IndepFun φ (w k) P := indep_of_indep_of_le_left (h.indep k) hφ.comap_le
    exact this.comp measurable_id hψ
  refine ⟨hi.bdd_mul hφ'.aestronglyMeasurable (.of_forall hK), ?_⟩
  have := hind.integral_fun_mul_eq_mul_integral hφ'.aestronglyMeasurable hi.aestronglyMeasurable
  rw [this, h0, mul_zero]

/-- One step along the grid. -/
lemma follow_step (h : GridData P n δ a 𝓖 X w e z) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {μ r C : ℝ} (hμ : 0 ≤ μ)
    (hr : 0 < r) (hC : 0 ≤ C)
    (hstep : ∀ x y δ w e : ℝ, r ≤ x → 0 < y → 0 ≤ δ → 0 ≤ e → y ≤ x + 3 * δ / x + √2 * w + e →
      (1 + μ ^ 2 * δ) * U μ x + √2 * U1 μ x * w + U2 μ x * (w ^ 2 - δ)
        - C * (e + |w| * δ + |w| * e + e ^ 2 + |w| ^ 3 + δ ^ 3) ≤ U μ y) {m : ℕ} (hm : m < n) :
    ∫ ω, follow μ r δ X z m ω ∂P - C * ∫ ω, stepError δ (w m) (e m) ω ∂P
      ≤ ∫ ω, follow μ r δ X z (m + 1) ω ∂P := by
  classical
  set D : ℝ := 1 + μ ^ 2 * δ with hD
  have hD1 : 1 ≤ D := by have := mul_nonneg (sq_nonneg μ) δ.coe_nonneg; linarith
  have hD0 : 0 < D := by linarith
  set ρ : ℝ := (D ^ (m + 1))⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hD1)
  have hρD : ρ * D = (D ^ m)⁻¹ := by rw [hρ, pow_succ]; field_simp
  let S : Set Ω := {ω | ∀ j ≤ m, r < X j ω}
  have hS : MeasurableSet[𝓖 m] S := h.measurableSet_alive r m
  let φ1 : Ω → ℝ := S.indicator fun ω => ρ * √2 * U1 μ (X m ω)
  let φ2 : Ω → ℝ := S.indicator fun ω => ρ * U2 μ (X m ω)
  have mφ1 : Measurable[𝓖 m] φ1 :=
    (((measurable_U1 μ).comp (h.meas m m le_rfl)).const_mul _).indicator hS
  have mφ2 : Measurable[𝓖 m] φ2 :=
    (((measurable_U2 μ).comp (h.meas m m le_rfl)).const_mul _).indicator hS
  have b1 : ∀ ω, |φ1 ω| ≤ ρ * √2 * -U1 μ r := by
    intro ω
    have h0 := U1_nonpos hμ hr
    by_cases hω : ω ∈ S
    · have hx : r < X m ω := hω m le_rfl
      simp only [φ1, Set.indicator_of_mem hω]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ρ * √2), abs_of_nonpos (U1_nonpos hμ (hr.trans hx))]
      exact mul_le_mul_of_nonneg_left (neg_le_neg (U1_mono hμ hr hx.le)) (by positivity)
    · simp only [φ1, Set.indicator_of_notMem hω, abs_zero]
      exact mul_nonneg (by positivity) (by linarith)
  have b2 : ∀ ω, |φ2 ω| ≤ ρ * U2 μ r := by
    intro ω
    have h0 := U2_nonneg hμ hr
    by_cases hω : ω ∈ S
    · have hx : r < X m ω := hω m le_rfl
      simp only [φ2, Set.indicator_of_mem hω]
      rw [abs_mul, abs_of_nonneg hρ0, abs_of_nonneg (U2_nonneg hμ (hr.trans hx))]
      exact mul_le_mul_of_nonneg_left (U2_anti hμ hr hx.le) hρ0
    · simp only [φ2, Set.indicator_of_notMem hω, abs_zero]
      positivity
  have iw : Integrable (w m) P := by
    refine (integrable_abs_pow (h.law m) 1).mono' (h.measw m).aestronglyMeasurable (.of_forall fun ω => ?_)
    simp
  have iw2 : Integrable (fun ω => w m ω ^ 2 - δ) P := by
    have : Integrable (fun ω => w m ω ^ 2) P := by simpa only [sq_abs] using integrable_abs_pow (h.law m) 2
    exact this.sub (integrable_const _)
  have z1 := h.integral_past_mul mφ1 b1 measurable_id iw (integral_eq_zero' (h.law m))
  have z2 := h.integral_past_mul (ψ := fun x => x ^ 2 - δ) mφ2 b2 (by fun_prop) iw2 (by
    have hi : Integrable (fun ω => w m ω ^ 2) P := by simpa only [sq_abs] using integrable_abs_pow (h.law m) 2
    rw [integral_sub hi (integrable_const _), integral_sq (h.law m)]
    simp)
  have iE := (h.stepError_bound hδ hδ1 hm).1
  have i0 := h.integrable_follow hμ r hm.le
  have i1 := h.integrable_follow hμ r (Nat.succ_le_of_lt hm)
  have key : ∀ᵐ ω ∂P, follow μ r δ X z m ω + φ1 ω * w m ω + φ2 ω * (w m ω ^ 2 - δ)
      - C * stepError δ (w m) (e m) ω ≤ follow μ r δ X z (m + 1) ω := by
    filter_upwards [h.pos, h.bound, h.step] with ω p1 p2 p3
    have hE : 0 ≤ stepError δ (w m) (e m) ω := by
      have := h.e_nonneg m ω
      unfold stepError
      positivity
    by_cases hω : ω ∈ S
    · have hx : r < X m ω := hω m le_rfl
      have hy := p1 (m + 1) hm
      have h1 := hstep (X m ω) (X (m + 1) ω) δ (w m ω) (e m ω) hx.le hy δ.coe_nonneg (h.e_nonneg m ω)
        (p3 m hm)
      have h2 := mul_le_mul_of_nonneg_left h1 hρ0
      have h3 : ρ * (C * stepError δ (w m) (e m) ω) ≤ C * stepError δ (w m) (e m) ω :=
        mul_le_of_le_one_left (mul_nonneg hC hE) hρ1
      have h4 : follow μ r δ X z m ω = ρ * D * U μ (X m ω) := by
        rw [hρD]; exact ite_eq_left hω
      have h5 : ρ * U μ (X (m + 1) ω) ≤ follow μ r δ X z (m + 1) ω := by
        by_cases hω' : ∀ j ≤ m + 1, r < X j ω
        · exact (ite_eq_left hω').ge
        · have hle : X (m + 1) ω ≤ r := by
            by_contra hcon
            refine hω' fun j hj => ?_
            rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
            · exact hω j (by omega)
            · rw [show j = m + 1 by omega]; exact not_le.1 hcon
          have hz := p2 (m + 1) hm
          have hz' : 1 / r ^ 2 ≤ z ω := by
            refine le_trans ?_ hz
            gcongr
          have : follow μ r δ X z (m + 1) ω = z ω := (ite_eq_right hω').trans (ite_eq_left hz')
          rw [this]
          exact (mul_le_of_le_one_left (U_pos μ hy).le hρ1).trans ((U_le hμ hy).trans hz)
      simp only [φ1, φ2, Set.indicator_of_mem hω]
      rw [h4]
      unfold stepError at h3 ⊢
      rw [← hD] at h2
      linarith
    · have h4 : follow μ r δ X z m ω = follow μ r δ X z (m + 1) ω := by
        have hω' : ¬ ∀ j ≤ m + 1, r < X j ω := fun hcon => hω fun j hj => hcon j (by omega)
        exact (ite_eq_right hω).trans (ite_eq_right hω').symm
      simp only [φ1, φ2, Set.indicator_of_notMem hω]
      rw [h4]
      nlinarith [mul_nonneg hC hE]
  have e1 : ∫ ω, φ1 ω * w m ω ∂P = 0 := z1.2
  have e2 : ∫ ω, φ2 ω * (w m ω ^ 2 - δ) ∂P = 0 := z2.2
  have k1 : Integrable (fun ω => φ1 ω * w m ω) P := z1.1
  have k2 : Integrable (fun ω => follow μ r δ X z m ω + φ1 ω * w m ω) P := i0.add k1
  have k3 : Integrable (fun ω => follow μ r δ X z m ω + φ1 ω * w m ω + φ2 ω * (w m ω ^ 2 - δ)) P :=
    k2.add z2.1
  have k4 : Integrable (fun ω => C * stepError δ (w m) (e m) ω) P := iE.const_mul C
  have := integral_mono_ae (k3.sub k4) i1 key
  refine le_trans (le_of_eq ?_) this
  change _ = ∫ ω, (follow μ r δ X z m ω + φ1 ω * w m ω + φ2 ω * (w m ω ^ 2 - δ)
    - C * stepError δ (w m) (e m) ω) ∂P
  rw [integral_sub k3 k4, integral_add k2 z2.1, integral_add i0 k1, integral_const_mul, e1, e2]
  ring

/-- **The estimate along the grid.** -/
theorem grid_bound (h : GridData P n δ a 𝓖 X w e z) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {μ r C : ℝ} (hμ : 0 ≤ μ)
    (hr : 0 < r) (hra : r < a) (hC : 0 ≤ C)
    (hstep : ∀ x y δ w e : ℝ, r ≤ x → 0 < y → 0 ≤ δ → 0 ≤ e → y ≤ x + 3 * δ / x + √2 * w + e →
      (1 + μ ^ 2 * δ) * U μ x + √2 * U1 μ x * w + U2 μ x * (w ^ 2 - δ)
        - C * (e + |w| * δ + |w| * e + e ^ 2 + |w| ^ 3 + δ ^ 3) ≤ U μ y) :
    U μ a ≤ ((1 + μ ^ 2 * δ) ^ n)⁻¹ * ∫ ω, z ω ∂P + ∫ ω in {ω | 1 / r ^ 2 ≤ z ω}, z ω ∂P
      + C * (∫ ω, ∑ k ∈ range n, e k ω ∂P + n * ((3 + thirdMoment + 14 * ∫ ω, z ω ∂P) * (√δ * δ))) := by
  classical
  set B := (3 + thirdMoment + 14 * ∫ ω, z ω ∂P) * (√(δ : ℝ) * δ)
  have ind : ∀ m ≤ n, U μ a ≤ ∫ ω, follow μ r δ X z m ω ∂P
      + C * (∑ k ∈ range m, ∫ ω, e k ω ∂P + m * B) := by
    intro m
    induction m with
    | zero =>
      intro _
      have : ∀ᵐ ω ∂P, follow μ r δ X z 0 ω = U μ a := by
        filter_upwards [h.start] with ω hω
        have : ∀ j ≤ 0, r < X j ω := fun j hj => by rw [Nat.le_zero.1 hj, hω]; exact hra
        rw [follow, ite_eq_left this, hω]; simp
      rw [integral_congr_ae this]; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := h.follow_step hδ hδ1 hμ hr hC hstep (Nat.lt_of_succ_le hm)
      have h3 := mul_le_mul_of_nonneg_left (h.stepError_bound hδ hδ1 (Nat.lt_of_succ_le hm)).2 hC
      rw [sum_range_succ]
      push_cast
      linarith
  have h1 := ind n le_rfl
  rw [integral_finsetSum _ fun k hk => h.integrable_e (mem_range.1 hk)]
  have mS : MeasurableSet {ω | 1 / r ^ 2 ≤ z ω} := measurableSet_le measurable_const h.measz
  have h2 : ∫ ω, follow μ r δ X z n ω ∂P ≤ ((1 + μ ^ 2 * δ) ^ n)⁻¹ * ∫ ω, z ω ∂P
      + ∫ ω in {ω | 1 / r ^ 2 ≤ z ω}, z ω ∂P := by
    rw [← integral_const_mul, ← integral_indicator mS, ← integral_add (h.intz.const_mul _)
      (h.intz.indicator mS)]
    refine integral_mono_ae (h.integrable_follow hμ r le_rfl)
      ((h.intz.const_mul _).add (h.intz.indicator mS)) ?_
    filter_upwards [h.pos, h.bound, h.z_nonneg] with ω p1 p2 p3
    have hD : 0 ≤ ((1 + μ ^ 2 * (δ : ℝ)) ^ n)⁻¹ := by positivity
    have hi : 0 ≤ Set.indicator {ω | 1 / r ^ 2 ≤ z ω} z ω := by
      by_cases hc : ω ∈ {ω | 1 / r ^ 2 ≤ z ω}
      · rw [Set.indicator_of_mem hc]; exact p3
      · rw [Set.indicator_of_notMem hc]
    unfold follow
    split_ifs with c1 c2
    · have := mul_le_mul_of_nonneg_left ((U_le hμ (p1 n le_rfl)).trans (p2 n le_rfl)) hD
      show _ ≤ _ + _
      linarith
    · have : Set.indicator {ω | 1 / r ^ 2 ≤ z ω} z ω = z ω := Set.indicator_of_mem (show ω ∈ {ω | _} from c2) z
      show _ ≤ _ + Set.indicator {ω | 1 / r ^ 2 ≤ z ω} z ω
      rw [this]
      have := mul_nonneg hD p3
      linarith
    · exact add_nonneg (mul_nonneg hD p3) hi
  linarith

end GridData

end ConicalMedianAndCriticalBlowup
