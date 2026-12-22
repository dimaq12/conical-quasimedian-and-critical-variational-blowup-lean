import ConicalMedianAndCriticalBlowup.DiscreteEstimate

/-! # The equation with additive noise and the second moment of the supremum

The equation `dx = (3 / x - x) dt - √2 dW` has additive noise. It is therefore an integral equation for
the paths and can be stated without a stochastic integral. By Itô's formula, which is not used in this
file, it is the equation for `x = 1 / y` if `dy = (y - y³) dt + √2 y² dW` and `y > 0`. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal ENNReal

namespace ConicalMedianAndCriticalBlowup

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A Brownian motion with respect to a filtration: a Brownian motion with (almost surely) continuous
paths which is adapted and whose increments are independent of the past. -/
structure IsFilteredBrownian (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  isBrownian : IsBrownianReal W P
  adapted : ∀ t, Measurable[𝓕 t] (W t)
  indep : ∀ s t, s ≤ t → Indep (𝓕 s) (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) P

/-- A positive global solution of `dx = (3 / x - x) dt - √2 dW`, `x 0 = a`: an adapted process with
continuous positive paths which satisfies the integrated equation. -/
structure IsPositiveSolution (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a : ℝ)
    (x : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : ∀ t, Measurable[𝓕 t] (x t)
  cont : ∀ᵐ ω ∂P, Continuous fun t => x t ω
  pos : ∀ᵐ ω ∂P, ∀ t, 0 < x t ω
  equation : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, x t ω
    = a + (∫ u in (0 : ℝ)..t, (3 / x u.toNNReal ω - x u.toNNReal ω)) - √2 * W t ω

variable {𝓕 : Filtration ℝ≥0 mΩ} {W x : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {a : ℝ}

lemma IsPositiveSolution.initial (hW : IsFilteredBrownian 𝓕 W P) (hx : IsPositiveSolution 𝓕 W P a x) :
    ∀ᵐ ω ∂P, x 0 ω = a := by
  filter_upwards [hx.equation, hW.isBrownian.eval_zero_ae_eq_zero] with ω h1 h2
  rw [h1 0, h2]; simp

/-- The increments of a solution, if `3 / x` is at most `c` on the interval. -/
lemma increment_le {ξ β : ℝ≥0 → ℝ} (hc : Continuous ξ) (hp : ∀ t, 0 < ξ t)
    (heq : ∀ t : ℝ≥0, ξ t = a + (∫ u in (0 : ℝ)..t, (3 / ξ u.toNNReal - ξ u.toNNReal)) - √2 * β t)
    {s t : ℝ≥0} (hst : s ≤ t) {c : ℝ} (hbd : ∀ u, s ≤ u → u ≤ t → 3 / ξ u ≤ c) :
    ξ t - ξ s - √2 * (β s - β t) ≤ c * (t - s) := by
  have hf : Continuous fun u : ℝ => 3 / ξ u.toNNReal - ξ u.toNNReal := by
    have h1 : Continuous fun u : ℝ => ξ u.toNNReal := hc.comp continuous_real_toNNReal
    exact (continuous_const.div h1 fun u => (hp _).ne').sub h1
  have h1 : ξ t - ξ s - √2 * (β s - β t) = ∫ u in (s : ℝ)..t, (3 / ξ u.toNNReal - ξ u.toNNReal) := by
    rw [heq t, heq s, ← intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 t)
      (hf.intervalIntegrable 0 s)]
    ring
  have hst' : (s : ℝ) ≤ t := hst
  rw [h1]
  calc _ ≤ ∫ _u in (s : ℝ)..t, c := by
        refine intervalIntegral.integral_mono_on hst' (hf.intervalIntegrable _ _)
          intervalIntegrable_const fun u hu => ?_
        have h2 := hbd u.toNNReal (NNReal.le_toNNReal_of_coe_le hu.1) (Real.toNNReal_le_iff_le_coe.2 hu.2)
        have h3 := hp u.toNNReal
        linarith
    _ = c * (t - s) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The points of the grid with `n` steps. -/
noncomputable def gridPt (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := k * (T / n)

/-- The reversed increment of the Brownian motion along the grid. -/
noncomputable def gridNoise (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n k : ℕ) (ω : Ω) : ℝ :=
  W (gridPt T n k) ω - W (gridPt T n (k + 1)) ω

/-- The part of an increment which exceeds that of the scheme with frozen drift `3 / x`. -/
noncomputable def gridExcess (W x : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n k : ℕ) (ω : Ω) : ℝ :=
  max (x (gridPt T n (k + 1)) ω - x (gridPt T n k) ω - 3 * (T / n : ℝ≥0) / x (gridPt T n k) ω
    - √2 * gridNoise W T n k ω) 0

lemma gridPt_mono (T : ℝ≥0) (n : ℕ) : Monotone (gridPt T n) := fun j k h => by
  unfold gridPt; gcongr

lemma gridPt_le {T : ℝ≥0} {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) : gridPt T n k ≤ T := by
  refine (gridPt_mono T n hk).trans (le_of_eq ?_)
  have : (n : ℝ≥0) ≠ 0 := by positivity
  rw [gridPt]; field_simp

lemma gridPt_succ (T : ℝ≥0) (n k : ℕ) : gridPt T n (k + 1) = gridPt T n k + T / n := by
  rw [gridPt, gridPt]; push_cast; ring

lemma gridPt_sub (T : ℝ≥0) (n k : ℕ) :
    (gridPt T n (k + 1) : ℝ) - gridPt T n k = ((T / n : ℝ≥0) : ℝ) := by
  rw [gridPt_succ, NNReal.coe_add]; ring

/-- A bound for the excess from a bound for the drift on the interval. -/
lemma gridExcess_le {T : ℝ≥0} {n k : ℕ} {ω : Ω} (hc : Continuous fun t => x t ω) (hp : ∀ t, 0 < x t ω)
    (heq : ∀ t : ℝ≥0, x t ω
      = a + (∫ u in (0 : ℝ)..t, (3 / x u.toNNReal ω - x u.toNNReal ω)) - √2 * W t ω)
    {η : ℝ} (hη : 0 ≤ η) (hbd : ∀ u, gridPt T n k ≤ u → u ≤ gridPt T n (k + 1) →
      3 / x u ω ≤ 3 / x (gridPt T n k) ω + η) :
    gridExcess W x T n k ω ≤ η * (T / n : ℝ≥0) := by
  refine max_le ?_ (by positivity)
  have h := increment_le hc hp heq (gridPt_mono T n k.le_succ) hbd
  rw [Nat.succ_eq_add_one, gridPt_sub] at h
  unfold gridNoise
  have e : 3 * ((T / n : ℝ≥0) : ℝ) / x (gridPt T n k) ω
      = 3 / x (gridPt T n k) ω * ((T / n : ℝ≥0) : ℝ) := by ring
  rw [e]
  linarith

/-- The values along the grid satisfy the hypotheses of the discrete estimate. -/
lemma gridData [IsProbabilityMeasure P] (hW : IsFilteredBrownian 𝓕 W P)
    (hx : IsPositiveSolution 𝓕 W P a x) {T : ℝ≥0} {z : Ω → ℝ} (iz : Integrable z P) (mz : Measurable z)
    (hz : ∀ᵐ ω ∂P, ∀ t ≤ T, 1 / x t ω ^ 2 ≤ z ω) {n : ℕ} (hn : 0 < n) :
    GridData P n (T / n) a (fun k => 𝓕 (gridPt T n k)) (fun k => x (gridPt T n k)) (gridNoise W T n)
      (gridExcess W x T n) z := by
  have mW : ∀ t, Measurable (W t) := fun t => (hW.adapted t).mono (𝓕.le t) le_rfl
  have mx : ∀ t, Measurable (x t) := fun t => (hx.adapted t).mono (𝓕.le t) le_rfl
  have mN : ∀ k, Measurable (gridNoise W T n k) := fun k => (mW _).sub (mW _)
  refine
    { le := fun k => 𝓕.le _
      meas := fun j k hjk => (hx.adapted _).mono (𝓕.mono (gridPt_mono T n hjk)) le_rfl
      law := fun k => ?_
      indep := fun k => ?_
      measw := mN
      mease := fun k => ?_
      start := ?_
      pos := ?_
      intz := iz
      measz := mz
      bound := ?_
      step := ?_
      e_nonneg := fun k ω => le_max_right _ _
      e_le := ?_ }
  · have h := hW.isBrownian.hasLaw_sub (gridPt T n k) (gridPt T n (k + 1))
    have e : nndist (gridPt T n k).1 (gridPt T n (k + 1)).1 = T / n := by
      ext
      rw [coe_nndist, dist_comm, Real.dist_eq]
      have := gridPt_sub T n k
      change |((gridPt T n (k + 1) : ℝ≥0) : ℝ) - gridPt T n k| = _
      rw [this, abs_of_nonneg (NNReal.coe_nonneg _)]
    rw [e] at h
    exact h
  · refine indep_of_indep_of_le_right (hW.indep _ _ (gridPt_mono T n k.le_succ)) ?_
    refine Measurable.comap_le ?_
    have h : Measurable[MeasurableSpace.comap
        (fun ω => W (gridPt T n (k + 1)) ω - W (gridPt T n k) ω) inferInstance]
        (fun ω => W (gridPt T n (k + 1)) ω - W (gridPt T n k) ω) := comap_measurable _
    have e : gridNoise W T n k = fun ω => -(W (gridPt T n (k + 1)) ω - W (gridPt T n k) ω) := by
      funext ω; simp [gridNoise]
    rw [e]
    exact h.neg
  · have := mx (gridPt T n k)
    have := mx (gridPt T n (k + 1))
    have := mN k
    unfold gridExcess
    fun_prop
  · have : gridPt T n 0 = 0 := by simp [gridPt]
    rw [this]; exact hx.initial hW
  · filter_upwards [hx.pos] with ω h k _ using h _
  · filter_upwards [hz] with ω h k hk using h _ (gridPt_le hn hk)
  · refine .of_forall fun ω k _ => ?_
    have := le_max_left (x (gridPt T n (k + 1)) ω - x (gridPt T n k) ω
      - 3 * (T / n : ℝ≥0) / x (gridPt T n k) ω - √2 * gridNoise W T n k ω) 0
    unfold gridExcess
    linarith
  · filter_upwards [hx.cont, hx.pos, hx.equation, hz] with ω h1 h2 h3 h4 k hk
    have hb : ∀ u ≤ T, 3 / x u ω ≤ 3 * √(z ω) := by
      intro u hu
      have : 1 / x u ω ≤ √(z ω) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow, one_pow]; exact h4 u hu
      calc 3 / x u ω = 3 * (1 / x u ω) := by ring
        _ ≤ _ := by gcongr
    have := gridExcess_le (T := T) (n := n) (k := k) h1 h2 h3 (η := 3 * √(z ω)) (by positivity)
      fun u _ hu => by
        have := hb u (hu.trans (gridPt_le hn hk))
        have h5 := h2 (gridPt T n k)
        have : 0 ≤ 3 / x (gridPt T n k) ω := by positivity
        linarith
    linarith

/-- The sum of the excesses tends to zero for a continuous path. -/
lemma tendsto_sum_gridExcess {T : ℝ≥0} {ω : Ω} (hc : Continuous fun t => x t ω) (hp : ∀ t, 0 < x t ω)
    (heq : ∀ t : ℝ≥0, x t ω
      = a + (∫ u in (0 : ℝ)..t, (3 / x u.toNNReal ω - x u.toNNReal ω)) - √2 * W t ω) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n + 1), gridExcess W x T (n + 1) k ω) atTop (𝓝 0) := by
  have hf : Continuous fun t => 3 / x t ω := continuous_const.div hc fun t => (hp t).ne'
  have hu := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d, hd, hd'⟩ := hu (ε / (T + 1)) (by positivity)
  have h0 : Tendsto (fun n : ℕ => (T : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds hd))
  refine ⟨N, fun n hn => ?_⟩
  have hnn : 0 ≤ ∑ k ∈ range (n + 1), gridExcess W x T (n + 1) k ω :=
    sum_nonneg fun k _ => le_max_right _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hle : ∑ k ∈ range (n + 1), gridExcess W x T (n + 1) k ω
      ≤ ∑ _k ∈ range (n + 1), ε / (T + 1) * ((T / (n + 1 : ℕ) : ℝ≥0) : ℝ) := by
    refine sum_le_sum fun k hk => gridExcess_le hc hp heq (by positivity) fun u h1 h2 => ?_
    have hk' : k + 1 ≤ n + 1 := mem_range.1 hk
    have a1 := gridPt_le (T := T) n.succ_pos (Nat.le_of_succ_le hk')
    have a2 := h2.trans (gridPt_le (T := T) n.succ_pos hk')
    have h3 : dist u (gridPt T (n + 1) k) < d := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h1))]
      have h4 := gridPt_sub T (n + 1) k
      have h5 : (u : ℝ) ≤ gridPt T (n + 1) (k + 1) := NNReal.coe_le_coe.2 h2
      have h6 := hN n hn
      rw [NNReal.coe_div, NNReal.coe_natCast] at h4
      linarith
    have := hd' u ⟨zero_le, a2⟩ _ ⟨zero_le, a1⟩ h3
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  refine hle.trans_lt ?_
  rw [sum_const, card_range, nsmul_eq_mul, NNReal.coe_div, NNReal.coe_natCast]
  have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc ((n + 1 : ℕ) : ℝ) * (ε / (T + 1) * (T / ((n + 1 : ℕ) : ℝ))) = ε * (T / (T + 1)) := by field_simp
    _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one (by positivity)]; linarith
    _ = ε := mul_one _

/-- The estimate after the passage to the limit in the grid. -/
lemma limit_bound [IsProbabilityMeasure P] (hW : IsFilteredBrownian 𝓕 W P)
    (hx : IsPositiveSolution 𝓕 W P a x) {T : ℝ≥0} (hT : 0 < T) {z : Ω → ℝ} (iz : Integrable z P)
    (mz : Measurable z) (hz : ∀ᵐ ω ∂P, ∀ t ≤ T, 1 / x t ω ^ 2 ≤ z ω) {μ r : ℝ} (hμ : 0 ≤ μ)
    (hr : 0 < r) (hra : r < a) :
    U μ a ≤ (Real.exp (μ ^ 2 * T))⁻¹ * ∫ ω, z ω ∂P + ∫ ω in {ω | 1 / r ^ 2 ≤ z ω}, z ω ∂P := by
  obtain ⟨C, hC, hstep⟩ := one_step hμ hr
  set K := 3 + thirdMoment + 14 * ∫ ω, z ω ∂P
  have hz0 : ∀ᵐ ω ∂P, 0 ≤ z ω := by
    filter_upwards [hz] with ω h using le_trans (by positivity) (h 0 zero_le)
  -- the step tends to zero
  have hδ : Tendsto (fun n : ℕ => ((T / (n + 1 : ℕ) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    exact (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp (tendsto_add_atTop_nat 1)
  -- the excesses
  have l1 : Tendsto (fun n : ℕ => ∫ ω, ∑ k ∈ range (n + 1), gridExcess W x T (n + 1) k ω ∂P) atTop
      (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω => ∑ k ∈ range (n + 1), gridExcess W x T (n + 1) k ω) (f := fun _ => 0)
      (fun ω => 3 * T * (1 + z ω)) ?_ (((integrable_const 1).add iz).const_mul _) ?_ ?_
    · simpa using this
    · exact fun n => (Finset.measurable_sum _ fun k _ =>
        (gridData hW hx iz mz hz n.succ_pos).mease k).aestronglyMeasurable
    · intro n
      filter_upwards [(gridData hW hx iz mz hz n.succ_pos).e_le, hz0] with ω h1 h2
      have hnn : 0 ≤ ∑ k ∈ range (n + 1), gridExcess W x T (n + 1) k ω :=
        sum_nonneg fun k _ => le_max_right _ _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hs : √(z ω) ≤ 1 + z ω := by
        nlinarith [Real.sq_sqrt h2, Real.sqrt_nonneg (z ω), sq_nonneg (√(z ω) - 1)]
      calc _ ≤ ∑ _k ∈ range (n + 1), 3 * ((T / (n + 1 : ℕ) : ℝ≥0) : ℝ) * √(z ω) :=
            sum_le_sum fun k hk => h1 k (mem_range.1 hk)
        _ = 3 * T * √(z ω) := by
            rw [sum_const, card_range, nsmul_eq_mul, NNReal.coe_div, NNReal.coe_natCast]
            have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ _ := by gcongr
    · filter_upwards [hx.cont, hx.pos, hx.equation] with ω h1 h2 h3 using
        tendsto_sum_gridExcess h1 h2 h3
  have l2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (K * (√((T / (n + 1 : ℕ) : ℝ≥0) : ℝ)
      * ((T / (n + 1 : ℕ) : ℝ≥0) : ℝ)))) atTop (𝓝 0) := by
    have e : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (K * (√((T / (n + 1 : ℕ) : ℝ≥0) : ℝ)
        * ((T / (n + 1 : ℕ) : ℝ≥0) : ℝ))) = K * T * √((T / (n + 1 : ℕ) : ℝ≥0) : ℝ) := by
      intro n
      have h1 : ((n + 1 : ℕ) : ℝ) * ((T / (n + 1 : ℕ) : ℝ≥0) : ℝ) = T := by
        have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [NNReal.coe_div, NNReal.coe_natCast]; field_simp
      linear_combination K * √((T / (n + 1 : ℕ) : ℝ≥0) : ℝ) * h1
    simp only [e]
    have := ((Real.continuous_sqrt.tendsto 0).comp hδ).const_mul (K * T)
    simpa using this
  have l3 : Tendsto (fun n : ℕ => ((1 + μ ^ 2 * ((T / (n + 1 : ℕ) : ℝ≥0) : ℝ)) ^ (n + 1))⁻¹) atTop
      (𝓝 (Real.exp (μ ^ 2 * T))⁻¹) := by
    have := ((Real.tendsto_one_add_div_pow_exp (μ ^ 2 * T)).comp (tendsto_add_atTop_nat 1)).inv₀
      (Real.exp_pos _).ne'
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, NNReal.coe_div, NNReal.coe_natCast, mul_div_assoc]
  have l4 := ((l3.mul_const (∫ ω, z ω ∂P)).add_const (∫ ω in {ω | 1 / r ^ 2 ≤ z ω}, z ω ∂P)).add
    ((l1.add l2).const_mul C)
  rw [add_zero, mul_zero, add_zero] at l4
  refine ge_of_tendsto l4 ?_
  have h1 : ∀ᶠ n : ℕ in atTop, ((T / (n + 1 : ℕ) : ℝ≥0) : ℝ) < 1 := hδ.eventually (gt_mem_nhds one_pos)
  filter_upwards [h1] with n hn
  have hpos : (0 : ℝ≥0) < T / (n + 1 : ℕ) := by positivity
  exact (gridData hW hx iz mz hz n.succ_pos).grid_bound hpos (by exact_mod_cast hn.le) hμ hr hra hC hstep

/-- **The supremum of `x⁻²` is not integrable.** Let `x` be a positive global solution of
`dx = (3 / x - x) dt - √2 dW`. Then `E sup_{t ≤ T} x_t⁻² = ∞` for every `T > 0`. -/
theorem lintegral_iSup_inv_sq [IsProbabilityMeasure P] (hW : IsFilteredBrownian 𝓕 W P)
    (hx : IsPositiveSolution 𝓕 W P a x) {T : ℝ≥0} (hT : 0 < T) :
    ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (1 / x t ω ^ 2) ∂P = ⊤ := by
  by_contra hfin
  have mx : ∀ t, Measurable (x t) := fun t => (hx.adapted t).mono (𝓕.le t) le_rfl
  have ha : 0 < a := by
    obtain ⟨ω, h1, h2⟩ := ((hx.initial hW).and hx.pos).exists
    exact h1 ▸ h2 0
  haveI : Nonempty (Set.Iic T) := ⟨⟨0, Set.mem_Iic.2 zero_le⟩⟩
  -- the supremum over a countable dense set
  let q := TopologicalSpace.denseSeq (Set.Iic T)
  let Z : Ω → ℝ≥0∞ := fun ω => ⨆ n, ENNReal.ofReal (1 / x (q n) ω ^ 2)
  have mZ : Measurable Z := Measurable.iSup fun n => by
    have := mx (q n); fun_prop
  have hZ : ∫⁻ ω, Z ω ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun ω => iSup_le fun n => ?_)
    exact le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ≤ T) => ENNReal.ofReal (1 / x t ω ^ 2)) (q n).1 (q n).2
  let z : Ω → ℝ := fun ω => (Z ω).toReal
  have mz : Measurable z := mZ.ennreal_toReal
  have iz : Integrable z P := integrable_toReal_of_lintegral_ne_top mZ.aemeasurable hZ
  have hz : ∀ᵐ ω ∂P, ∀ t ≤ T, 1 / x t ω ^ 2 ≤ z ω := by
    filter_upwards [ae_lt_top mZ hZ, hx.cont, hx.pos] with ω h1 h2 h3 t ht
    refine (TopologicalSpace.denseRange_denseSeq (Set.Iic T)).induction_on
      (p := fun s : Set.Iic T => 1 / x s ω ^ 2 ≤ z ω) ⟨t, ht⟩ ?_ fun n => ?_
    · refine isClosed_le ?_ continuous_const
      have : Continuous fun s : Set.Iic T => x s ω := h2.comp continuous_subtype_val
      exact continuous_const.div (this.pow 2) fun s => pow_ne_zero 2 (h3 _).ne'
    · refine (ENNReal.ofReal_le_iff_le_toReal h1.ne).1 ?_
      exact le_iSup (fun n => ENNReal.ofReal (1 / x (q n) ω ^ 2)) n
  have hz0 : ∀ᵐ ω ∂P, 0 ≤ z ω := .of_forall fun ω => ENNReal.toReal_nonneg
  set I := ∫ ω, z ω ∂P with hI
  -- the level `r` tends to zero
  have main : ∀ μ : ℝ, 0 ≤ μ → U μ a ≤ (Real.exp (μ ^ 2 * T))⁻¹ * I := by
    intro μ hμ
    have mS : ∀ j : ℕ, MeasurableSet {ω | 1 / (a / (j + 2)) ^ 2 ≤ z ω} := fun j =>
      measurableSet_le measurable_const mz
    have l1 : Tendsto (fun j : ℕ => ∫ ω in {ω | 1 / (a / (j + 2)) ^ 2 ≤ z ω}, z ω ∂P) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (μ := P)
        (F := fun (j : ℕ) ω => Set.indicator {ω | 1 / (a / (j + 2)) ^ 2 ≤ z ω} z ω) (f := fun _ => 0)
        z (fun j => (mz.indicator (mS j)).aestronglyMeasurable) iz ?_ ?_
      · simp only [integral_zero] at this
        refine this.congr fun j => integral_indicator (mS j)
      · refine fun j => hz0.mono fun ω h => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _)]
        exact Set.indicator_le_self' (fun _ _ => h) ω
      · refine .of_forall fun ω => tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (z ω * a ^ 2)
        filter_upwards [eventually_ge_atTop N] with j hj
        refine (Set.indicator_of_notMem ?_ _).symm
        simp only [Set.mem_ofPred_eq, not_le]
        rw [div_pow, one_div_div, lt_div_iff₀ (by positivity)]
        have : (N : ℝ) ≤ j := by exact_mod_cast hj
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have l2 := l1.const_add ((Real.exp (μ ^ 2 * T))⁻¹ * I)
    rw [add_zero] at l2
    refine ge_of_tendsto' l2 fun j => ?_
    exact limit_bound hW hx hT iz mz hz hμ (by positivity) (by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) j])
  -- the parameter `μ` tends to infinity
  have hT' : (0 : ℝ) < T := hT
  have hI0 : 0 ≤ I := integral_nonneg fun ω => ENNReal.toReal_nonneg
  set μ : ℝ := (a + 1) / T + a ^ 2 * I with hμ
  have hμ1 : 0 ≤ μ := by positivity
  have h1 := main μ hμ1
  rw [U, ← Real.exp_neg] at h1
  have h2 : Real.exp (μ ^ 2 * T - μ * a) ≤ a ^ 2 * I := by
    have h3 : Real.exp (μ ^ 2 * T - μ * a) = Real.exp (μ ^ 2 * T) * Real.exp (-(μ * a)) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : Real.exp (-(μ * a)) ≤ a ^ 2 * (Real.exp (-(μ ^ 2 * T)) * I) := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)] at h1; exact h1
    rw [h3]
    calc _ ≤ Real.exp (μ ^ 2 * T) * (a ^ 2 * (Real.exp (-(μ ^ 2 * T)) * I)) := by gcongr
      _ = a ^ 2 * I * (Real.exp (μ ^ 2 * T) * Real.exp (-(μ ^ 2 * T))) := by ring
      _ = a ^ 2 * I := by rw [← Real.exp_add]; simp
  have h5 : μ ≤ μ ^ 2 * T - μ * a := by
    have : a + 1 ≤ μ * T := by
      rw [hμ, add_mul, div_mul_cancel₀ _ hT'.ne']
      have : 0 ≤ a ^ 2 * I * T := by positivity
      linarith
    nlinarith
  have h6 := Real.add_one_le_exp (μ ^ 2 * T - μ * a)
  have h7 : a ^ 2 * I ≤ μ := by
    rw [hμ]
    have : 0 ≤ (a + 1) / T := by positivity
    linarith
  linarith

/-- The same statement for `y = 1 / x`. -/
theorem lintegral_iSup_sq_reciprocal [IsProbabilityMeasure P] (hW : IsFilteredBrownian 𝓕 W P)
    {y : ℝ≥0 → Ω → ℝ} {y₀ : ℝ} (hy : IsPositiveSolution 𝓕 W P (1 / y₀) fun t ω => 1 / y t ω)
    {T : ℝ≥0} (hT : 0 < T) :
    ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (y t ω ^ 2) ∂P = ⊤ := by
  have h := lintegral_iSup_inv_sq hW hy hT
  simpa only [div_pow, one_pow, one_div_one_div] using h

/-- **No continuity at zero.** Let `yⁿ > 0` be such that `1 / yⁿ` solves `dx = (3 / x - x) dt - √2 dW`,
with initial values `yⁿ₀ → 0`. Then `E sup_{t ≤ T} |yⁿ_t|²` is infinite for all `n` and does not tend
to `0`. -/
theorem no_continuity_at_zero [IsProbabilityMeasure P] (hW : IsFilteredBrownian 𝓕 W P)
    {y : ℕ → ℝ≥0 → Ω → ℝ} (hy : ∀ n : ℕ, IsPositiveSolution 𝓕 W P (n + 1) fun t ω => 1 / y n t ω)
    {T : ℝ≥0} (hT : 0 < T) :
    (∀ᵐ ω ∂P, ∀ n : ℕ, y n 0 ω = 1 / ((n : ℝ) + 1)) ∧
    (∀ n, ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (y n t ω ^ 2) ∂P = ⊤) ∧
    ¬ Tendsto (fun n => ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (y n t ω ^ 2) ∂P) atTop (𝓝 0) := by
  have h : ∀ n, ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (y n t ω ^ 2) ∂P = ⊤ := fun n =>
    lintegral_iSup_sq_reciprocal hW (y₀ := 1 / ((n : ℝ) + 1)) (by simpa using hy n) hT
  refine ⟨ae_all_iff.2 fun n => ?_, h, ?_⟩
  · filter_upwards [(hy n).initial hW] with ω hω
    rw [← hω, one_div_one_div]
  · simp only [h]
    intro hcon
    exact ENNReal.top_ne_zero (tendsto_nhds_unique tendsto_const_nhds hcon)

end ConicalMedianAndCriticalBlowup
