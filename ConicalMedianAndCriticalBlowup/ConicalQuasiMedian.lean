import ConicalMedianAndCriticalBlowup.Sperner

/-! # Three closed cones of angle `2π/3` with prescribed directions -/

open MeasureTheory Filter Topology ComplexConjugate
open scoped ENNReal

namespace ConicalMedianAndCriticalBlowup

/-- The closed cone `{z : Re (ū z) ≥ cos (θ/2) |z|}` with direction `u` and total angle `θ`. -/
def cone (u : ℂ) (θ : ℝ) : Set ℂ := {z | Real.cos (θ / 2) * ‖z‖ ≤ (conj u * z).re}

/-- The directions `e^{i(α + 2πj/3)}`, `j = 0, 1, 2`. -/
noncomputable def dir (α : ℝ) (j : Fin 3) : ℂ :=
  Complex.exp ((α + 2 * Real.pi * (j : ℕ) / 3 : ℝ) * Complex.I)

/-- The three cones of angle `2π/3` with the directions `dir α j`. -/
noncomputable def cone3 (α : ℝ) (j : Fin 3) : Set ℂ := cone (dir α j) (2 * Real.pi / 3)

lemma mem_cone3 {α : ℝ} {j : Fin 3} {z : ℂ} :
    z ∈ cone3 α j ↔ ‖z‖ / 2 ≤ (conj (dir α j) * z).re := by
  rw [cone3, cone, Set.mem_ofPred_eq, show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring,
    Real.cos_pi_div_three]
  constructor <;> intro h <;> linarith

lemma isClosed_cone (u : ℂ) (θ : ℝ) : IsClosed (cone u θ) :=
  isClosed_le (by fun_prop) (by fun_prop)

lemma norm_dir (α : ℝ) (j : Fin 3) : ‖dir α j‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma re_conj_dir_mul (α : ℝ) (j : Fin 3) (z : ℂ) : (conj (dir α j) * z).re
    = Real.cos (α + 2 * Real.pi * (j : ℕ) / 3) * z.re + Real.sin (α + 2 * Real.pi * (j : ℕ) / 3) * z.im := by
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, dir, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

lemma cos_sin_third : Real.cos (2 * Real.pi / 3) = -1 / 2 ∧ Real.sin (2 * Real.pi / 3) = √3 / 2 ∧
    Real.cos (4 * Real.pi / 3) = -1 / 2 ∧ Real.sin (4 * Real.pi / 3) = -(√3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  · rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  · rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]

/-- The three coordinates `Re (ū_j z)`, written with the first direction and its normal. -/
lemma coords (α : ℝ) (z : ℂ) : ∃ a b : ℝ, a ^ 2 + b ^ 2 = ‖z‖ ^ 2 ∧
    (conj (dir α 0) * z).re = a ∧ (conj (dir α 1) * z).re = -a / 2 + √3 / 2 * b ∧
    (conj (dir α 2) * z).re = -a / 2 - √3 / 2 * b := by
  obtain ⟨c1, s1, c2, s2⟩ := cos_sin_third
  refine ⟨Real.cos α * z.re + Real.sin α * z.im, -Real.sin α * z.re + Real.cos α * z.im, ?_, ?_, ?_, ?_⟩
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linear_combination (z.re ^ 2 + z.im ^ 2) * Real.sin_sq_add_cos_sq α
  · rw [re_conj_dir_mul]; simp
  · rw [re_conj_dir_mul, show α + 2 * Real.pi * ((1 : Fin 3) : ℕ) / 3 = α + 2 * Real.pi / 3 by simp,
      Real.cos_add, Real.sin_add, c1, s1]
    ring
  · rw [re_conj_dir_mul, show α + 2 * Real.pi * ((2 : Fin 3) : ℕ) / 3 = α + 4 * Real.pi / 3 by
        simp; ring, Real.cos_add, Real.sin_add, c2, s2]
    ring

/-- The sum of the three coordinates vanishes. -/
lemma sum_coords (α : ℝ) (z : ℂ) : ∑ j, (conj (dir α j) * z).re = 0 := by
  obtain ⟨a, b, -, h0, h1, h2⟩ := coords α z
  rw [Fin.sum_univ_three, h0, h1, h2]; ring

lemma sum_sq_coords (α : ℝ) (z : ℂ) : ∑ j, (conj (dir α j) * z).re ^ 2 = 3 / 2 * ‖z‖ ^ 2 := by
  obtain ⟨a, b, h, h0, h1, h2⟩ := coords α z
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_three, h0, h1, h2, ← h]
  linear_combination b ^ 2 / 2 * h3

/-- The three cones cover the plane. -/
theorem iUnion_cone3 (α : ℝ) : ⋃ j, cone3 α j = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  by_contra h
  simp only [Set.mem_iUnion, mem_cone3, not_exists, not_le] at h
  have h1 := sum_coords α z
  have h2 := sum_sq_coords α z
  rw [Fin.sum_univ_three] at h1 h2
  have a0 := h 0
  have a1 := h 1
  have a2 := h 2
  nlinarith [mul_pos (sub_pos.2 a0) (by linarith : 0 < ‖z‖ + (conj (dir α 0) * z).re),
    mul_pos (sub_pos.2 a1) (by linarith : 0 < ‖z‖ + (conj (dir α 1) * z).re),
    mul_pos (sub_pos.2 a2) (by linarith : 0 < ‖z‖ + (conj (dir α 2) * z).re)]

lemma re_conj_dir_dir (α : ℝ) {i j : Fin 3} (h : i ≠ j) : (conj (dir α j) * dir α i).re = -1 / 2 := by
  have h1 := sum_coords α (dir α i)
  have h2 := sum_sq_coords α (dir α i)
  have h3 : (conj (dir α i) * dir α i).re = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_dir]
    norm_num
  rw [norm_dir] at h2
  rw [Fin.sum_univ_three] at h1 h2
  have key : ∀ b c : ℝ, 1 + b + c = 0 → 1 + b ^ 2 + c ^ 2 = 3 / 2 → b = -1 / 2 ∧ c = -1 / 2 := by
    intro b c h h'
    have : (b - c) ^ 2 = 0 := by nlinarith
    have : b - c = 0 := by simpa using this
    constructor <;> linarith
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rw [h3] at h1 h2
  · exact absurd rfl h
  · exact (key _ _ h1 (by linarith)).1
  · exact (key _ _ h1 (by linarith)).2
  · exact (key _ (conj (dir α 2) * dir α 1).re (by linarith) (by linarith)).1
  · exact absurd rfl h
  · exact (key _ (conj (dir α 0) * dir α 1).re (by linarith) (by linarith)).1
  · exact (key _ (conj (dir α 1) * dir α 2).re (by linarith) (by linarith)).1
  · exact (key _ (conj (dir α 0) * dir α 2).re (by linarith) (by linarith)).1
  · exact absurd rfl h

/-- The points `m` for which the translate `m + Γ` of a closed set carries at least the mass `c` form
a closed set. -/
lemma isClosed_superlevel (ν : Measure ℂ) [IsFiniteMeasure ν] {Γ : Set ℂ} (hΓ : IsClosed Γ)
    (c : ℝ≥0∞) : IsClosed {m : ℂ | c ≤ ν ((fun z => m + z) '' Γ)} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro m hm
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hm
  have hcl : IsClosed ((fun z => m + z) '' Γ) := (Homeomorph.addLeft m).isClosedMap _ hΓ
  have ht := tendsto_measure_cthickening_of_isClosed (μ := ν) (s := (fun z => m + z) '' Γ)
    ⟨1, one_pos, measure_ne_top _ _⟩ hcl
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (ht.eventually (gt_mem_nhds hm))
  refine ⟨ε / 2, by positivity, fun m' hm' => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  refine lt_of_le_of_lt (measure_mono ?_) (h (y := ε / 2) ?_)
  · rintro _ ⟨z, hz, rfl⟩
    refine Metric.mem_cthickening_of_dist_le _ (m + z) _ _ ⟨z, hz, rfl⟩ ?_
    rw [dist_add_right]
    exact (Metric.mem_ball.1 hm').le
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith

/-- **Three cones with prescribed directions and prescribed proportions.** For every Borel
probability measure on the plane, every `α` and all positive `c₀ + c₁ + c₂ = 1` there is a point `m`
such that the cone of angle `2π/3` with vertex `m` and direction `e^{i(α + 2πj/3)}` has at least the
measure `c_j`, for `j = 0, 1, 2`. -/
theorem conical_proportions (ν : Measure ℂ) [IsProbabilityMeasure ν] (α : ℝ) (c : Fin 3 → ℝ≥0∞)
    (hc : ∀ j, c j ≠ 0) (hsum : ∑ j, c j = 1) :
    ∃ m : ℂ, ∀ j, c j ≤ ν ((fun z => m + z) '' cone3 α j) := by
  -- a ball which carries almost all the mass
  have hball : ∃ R : ℝ, 0 < R ∧ ∀ j, ν {z | R ≤ ‖z‖} < c j := by
    have h0 : Tendsto (fun n : ℕ => ν {z : ℂ | ((n : ℕ) : ℝ) ≤ ‖z‖}) atTop (𝓝 0) := by
      have : (⋂ n : ℕ, {z : ℂ | ((n : ℕ) : ℝ) ≤ ‖z‖}) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z hz => ?_
        obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
        exact absurd (Set.mem_iInter.1 hz n) (not_le.2 hn)
      rw [← measure_empty (μ := ν), ← this]
      refine tendsto_measure_iInter_atTop
        (fun n => (isClosed_le continuous_const continuous_norm).nullMeasurableSet) ?_ ⟨0, measure_ne_top _ _⟩
      intro m n h z hz
      have hz' : ((n : ℕ) : ℝ) ≤ ‖z‖ := hz
      have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
      exact hmn.trans hz'
    obtain ⟨n, hn, hn'⟩ := ((eventually_all.2 fun j =>
      h0.eventually (gt_mem_nhds (pos_iff_ne_zero.2 (hc j)))).and (eventually_gt_atTop 0)).exists
    exact ⟨n, by exact_mod_cast hn', hn⟩
  obtain ⟨R, hR, hball⟩ := hball
  let F : Fin 3 → Set ℂ := fun j => {m | c j ≤ ν ((fun z => m + z) '' cone3 α j)}
  -- one of the three inequalities holds at every point
  have hall : ∀ m, ∃ j, m ∈ F j := by
    intro m
    by_contra h
    push Not at h
    have h' : ∀ j, ν ((fun z => m + z) '' cone3 α j) < c j := fun j => not_le.1 (h j)
    have h1 : (1 : ℝ≥0∞) ≤ ∑ j, ν ((fun z => m + z) '' cone3 α j) := by
      rw [← measure_univ (μ := ν)]
      refine (measure_mono ?_).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))
      intro z _
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ((iUnion_cone3 α).symm ▸ Set.mem_univ (z - m))
      exact Set.mem_iUnion.2 ⟨j, z - m, hj, by simp⟩
    have h2 : ∑ j, ν ((fun z => m + z) '' cone3 α j) < ∑ j, c j :=
      ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h' j
    exact absurd (h1.trans_lt h2) (by simp [hsum])
  obtain ⟨m, -, hm⟩ := kkm_triangle (fun j => ((-(2 * R) : ℝ) : ℂ) * dir α j) F
    (fun j => isClosed_superlevel ν (isClosed_cone _ _) _) (by
      intro I _ m hm
      obtain ⟨j, hj⟩ := hall m
      refine Set.mem_iUnion₂.2 ⟨j, ?_, hj⟩
      by_contra hjI
      -- the hull lies in the half-plane `Re (ū_j z) ≥ R`
      have hhalf : R ≤ (conj (dir α j) * m).re := by
        have hconv : Convex ℝ {z : ℂ | R ≤ (conj (dir α j) * z).re} := by
          refine convex_halfSpace_ge (f := fun z : ℂ => (conj (dir α j) * z).re) ⟨?_, ?_⟩ R
          · intro x y; simp [mul_add]
          · intro r x
            simp only [Complex.real_smul, smul_eq_mul]
            rw [mul_left_comm, Complex.re_ofReal_mul]
        refine convexHull_min ?_ hconv hm
        rintro _ ⟨i, hi, rfl⟩
        have hij : i ≠ j := fun h => hjI (h ▸ hi)
        simp only [Set.mem_ofPred_eq]
        rw [mul_left_comm, Complex.re_ofReal_mul, re_conj_dir_dir α hij]
        linarith
      refine absurd (le_trans hj (measure_mono ?_)) (not_le.2 (hball j))
      rintro _ ⟨z, hz, rfl⟩
      have hz' := mem_cone3.1 hz
      have h1 : R ≤ (conj (dir α j) * (m + z)).re := by
        rw [mul_add, Complex.add_re]
        linarith [norm_nonneg z]
      refine h1.trans ((Complex.re_le_norm _).trans ?_)
      rw [norm_mul, Complex.norm_conj, norm_dir, one_mul])
  exact ⟨m, hm⟩

/-- **The quasi-median with three cones.** Each of the three closed cones of angle `2π/3` with
prescribed directions has at least one third of the mass, after a common translation. -/
theorem conical_quasimedian_one_third (ν : Measure ℂ) [IsProbabilityMeasure ν] (α : ℝ) :
    ∃ m : ℂ, ∀ j, (1 : ℝ≥0∞) / 3 ≤ ν ((fun z => m + z) '' cone3 α j) := by
  refine conical_proportions ν α (fun _ => 1 / 3) (fun j => by simp) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  exact ENNReal.mul_div_cancel (by simp) (by simp)

/-- Two of the three cones meet in a set of Lebesgue measure zero. -/
lemma volume_inter_cone3 (α : ℝ) {i j : Fin 3} (h : i ≠ j) :
    (volume : Measure ℂ) (cone3 α i ∩ cone3 α j) = 0 := by
  obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := by revert i j; decide
  -- on the intersection the two coordinates are equal
  let f : ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun z => (conj (dir α i) * z).re - (conj (dir α j) * z).re
      map_add' := fun x y => by simp [mul_add]; ring
      map_smul' := fun r x => by
        simp only [Complex.real_smul, smul_eq_mul, RingHom.id_apply]
        rw [mul_left_comm, Complex.re_ofReal_mul, mul_left_comm, Complex.re_ofReal_mul]; ring }
  refine measure_mono_null (t := (LinearMap.ker f : Set ℂ)) ?_ (Measure.addHaar_submodule _ _ ?_)
  · rintro z ⟨hi, hj⟩
    rw [mem_cone3] at hi hj
    have h1 := sum_coords α z
    have h2 := sum_sq_coords α z
    have h1' : (conj (dir α i) * z).re + (conj (dir α j) * z).re + (conj (dir α k) * z).re = 0 := by
      rw [Fin.sum_univ_three] at h1
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith
    have h2' : (conj (dir α i) * z).re ^ 2 + (conj (dir α j) * z).re ^ 2 + (conj (dir α k) * z).re ^ 2
        = 3 / 2 * ‖z‖ ^ 2 := by
      rw [Fin.sum_univ_three] at h2
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith
    have h3 : |(conj (dir α k) * z).re| ≤ ‖z‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, norm_dir, one_mul]
    have h4 := (abs_le.1 h3).1
    have h5 := norm_nonneg z
    show (conj (dir α i) * z).re - (conj (dir α j) * z).re = 0
    linarith
  · intro htop
    have h1 : f (dir α i) = 0 := by
      have : dir α i ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
      exact this
    have h2 : f (dir α i) = (conj (dir α i) * dir α i).re - (conj (dir α j) * dir α i).re := rfl
    rw [re_conj_dir_dir α h, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, norm_dir] at h2
    rw [h1] at h2
    norm_num at h2

/-- For an absolutely continuous measure the three cones with a common vertex share the whole mass. -/
theorem sum_cone3_of_absolutelyContinuous (ν : Measure ℂ) [IsProbabilityMeasure ν] (hν : ν ≪ volume)
    (α : ℝ) (m : ℂ) : ∑ j, ν ((fun z => m + z) '' cone3 α j) = 1 := by
  have hmeas : ∀ j, MeasurableSet ((fun z => m + z) '' cone3 α j) := fun j =>
    ((Homeomorph.addLeft m).isClosedMap _ (isClosed_cone _ _)).measurableSet
  have hnull : Pairwise (Function.onFun (AEDisjoint ν) fun j => (fun z => m + z) '' cone3 α j) := by
    intro i j hij
    refine hν ?_
    rw [← Set.image_inter (add_right_injective m)]
    have := measure_preimage_add (volume : Measure ℂ) (-m) (cone3 α i ∩ cone3 α j)
    rw [Set.image_add_left, this, volume_inter_cone3 α hij]
  rw [← tsum_fintype (L := .unconditional (Fin 3)), ← measure_iUnion₀ hnull fun j => (hmeas j).nullMeasurableSet,
    ← Set.image_iUnion, iUnion_cone3, Set.image_univ_of_surjective (add_left_surjective m), measure_univ]

/-- **The proportions are attained exactly** by absolutely continuous measures. -/
theorem conical_proportions_eq (ν : Measure ℂ) [IsProbabilityMeasure ν] (hν : ν ≪ volume) (α : ℝ)
    (c : Fin 3 → ℝ≥0∞) (hc : ∀ j, c j ≠ 0) (hsum : ∑ j, c j = 1) :
    ∃ m : ℂ, ∀ j, ν ((fun z => m + z) '' cone3 α j) = c j := by
  obtain ⟨m, hm⟩ := conical_proportions ν α c hc hsum
  refine ⟨m, fun j => ?_⟩
  by_contra hne
  have hfin : ∀ i, c i ≠ ⊤ := fun i => ne_top_of_le_ne_top (measure_ne_top ν _) (hm i)
  have h1 : ∑ i, (c i).toReal < ∑ i, (ν ((fun z => m + z) '' cone3 α i)).toReal := by
    refine Finset.sum_lt_sum (fun i _ => ENNReal.toReal_mono (measure_ne_top _ _) (hm i))
      ⟨j, Finset.mem_univ _, ?_⟩
    exact (ENNReal.toReal_lt_toReal (hfin j) (measure_ne_top _ _)).2 (lt_of_le_of_ne (hm j) (Ne.symm hne))
  rw [← ENNReal.toReal_sum fun i _ => hfin i, ← ENNReal.toReal_sum fun i _ => measure_ne_top _ _, hsum,
    sum_cone3_of_absolutelyContinuous ν hν α m] at h1
  exact lt_irrefl _ h1

/-- **One third cannot be improved**: for an absolutely continuous measure, wherever the vertex is, one
of the three cones has at most one third of the mass. -/
theorem one_third_optimal (ν : Measure ℂ) [IsProbabilityMeasure ν] (hν : ν ≪ volume) (α : ℝ) (m : ℂ) :
    ∃ j, ν ((fun z => m + z) '' cone3 α j) ≤ 1 / 3 := by
  by_contra h
  push Not at h
  have h1 : ∑ _j : Fin 3, (1 : ℝ≥0∞) / 3 < ∑ j, ν ((fun z => m + z) '' cone3 α j) :=
    ENNReal.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
  rw [sum_cone3_of_absolutelyContinuous ν hν α m] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h1
  rw [ENNReal.mul_div_cancel (by simp) (by simp)] at h1
  exact lt_irrefl _ h1

end ConicalMedianAndCriticalBlowup
