import Mathlib

/-! # The function `x⁻² e^{-μx}`

For `U x = x⁻² e^{-μx}` one has `U'' + (3 / x) U' = (μ² + μ / x) U`. Since the derivatives of `U` have
alternating signs, Taylor's formula gives a lower bound for `U y` for all positive `y`, however close
to zero. -/

namespace ConicalMedianAndCriticalBlowup

/-- The function `U x = x⁻² e^{-μx}`. -/
noncomputable def U (μ x : ℝ) : ℝ := 1 / x ^ 2 * Real.exp (-(μ * x))

/-- The first derivative of `U`. -/
noncomputable def U1 (μ x : ℝ) : ℝ := -((2 / x ^ 3 + μ / x ^ 2) * Real.exp (-(μ * x)))

/-- The second derivative of `U`. -/
noncomputable def U2 (μ x : ℝ) : ℝ := (6 / x ^ 4 + 4 * μ / x ^ 3 + μ ^ 2 / x ^ 2) * Real.exp (-(μ * x))

/-- The third derivative of `U`. -/
noncomputable def U3 (μ x : ℝ) : ℝ :=
  -((24 / x ^ 5 + 18 * μ / x ^ 4 + 6 * μ ^ 2 / x ^ 3 + μ ^ 3 / x ^ 2) * Real.exp (-(μ * x)))

lemma hasDerivAt_expNeg (μ x : ℝ) :
    HasDerivAt (fun x => Real.exp (-(μ * x))) (Real.exp (-(μ * x)) * -μ) x := by
  have := ((hasDerivAt_id x).const_mul μ).neg.exp
  simpa using this

lemma hasDerivAt_inv_pow (c : ℝ) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => c / x ^ n) (-(n * c / x ^ (n + 1))) x := by
  have h := (hasDerivAt_pow n x).fun_inv (pow_ne_zero n hx) |>.const_mul c
  simp only [← div_eq_mul_inv] at h
  convert h using 1
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel]; field_simp; ring

lemma hasDerivAt_U (μ : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (U μ) (U1 μ x) x := by
  refine ((hasDerivAt_inv_pow 1 2 hx.ne').mul (hasDerivAt_expNeg μ x)).congr_deriv ?_
  unfold U1; push_cast; ring

lemma hasDerivAt_U1 (μ : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (U1 μ) (U2 μ x) x := by
  refine ((((hasDerivAt_inv_pow 2 3 hx.ne').add (hasDerivAt_inv_pow μ 2 hx.ne')).mul
    (hasDerivAt_expNeg μ x)).neg).congr_deriv ?_
  unfold U2; simp only [Pi.add_apply]; push_cast; ring

lemma hasDerivAt_U2 (μ : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (U2 μ) (U3 μ x) x := by
  refine ((((hasDerivAt_inv_pow 6 4 hx.ne').add (hasDerivAt_inv_pow (4 * μ) 3 hx.ne')).add
    (hasDerivAt_inv_pow (μ ^ 2) 2 hx.ne')).mul (hasDerivAt_expNeg μ x)).congr_deriv ?_
  unfold U3; simp only [Pi.add_apply]; push_cast; ring

/-- The differential inequality `U'' + (3 / x) U' ≥ μ² U`, in the form of an identity. -/
lemma generator_U (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    U2 μ x + 3 / x * U1 μ x = μ ^ 2 * U μ x + μ / x ^ 3 * Real.exp (-(μ * x)) := by
  rw [U2, U1, U]; field_simp; ring

lemma U_pos (μ : ℝ) {x : ℝ} (hx : 0 < x) : 0 < U μ x := by rw [U]; positivity

lemma U_le {μ x : ℝ} (hμ : 0 ≤ μ) (hx : 0 < x) : U μ x ≤ 1 / x ^ 2 := by
  rw [U]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  have := mul_nonneg hμ hx.le
  linarith

lemma U1_nonpos {μ x : ℝ} (hμ : 0 ≤ μ) (hx : 0 < x) : U1 μ x ≤ 0 := by
  rw [U1, neg_nonpos]; positivity

lemma U2_nonneg {μ x : ℝ} (hμ : 0 ≤ μ) (hx : 0 < x) : 0 ≤ U2 μ x := by rw [U2]; positivity

lemma U3_nonpos {μ x : ℝ} (hμ : 0 ≤ μ) (hx : 0 < x) : U3 μ x ≤ 0 := by
  rw [U3, neg_nonpos]; positivity

lemma le_of_deriv_nonneg {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ z ∈ s, HasDerivAt f (f' z) z) (h0 : ∀ z ∈ s, 0 ≤ f' z) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≤ y) : f x ≤ f y :=
  monotoneOn_of_deriv_nonneg hs (fun z hz => (h z hz).continuousAt.continuousWithinAt)
    (fun z hz => (h z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z (interior_subset hz)).deriv ▸ h0 z (interior_subset hz)) hx hy hxy

lemma U_anti {μ x y : ℝ} (hμ : 0 ≤ μ) (hx : 0 < x) (h : x ≤ y) : U μ y ≤ U μ x := by
  have := le_of_deriv_nonneg (convex_Ioi (0 : ℝ)) (fun z hz => (hasDerivAt_U μ hz).neg)
    (fun z hz => neg_nonneg.2 (U1_nonpos hμ hz)) hx (hx.trans_le h) h
  simpa using this

lemma U1_mono {μ x y : ℝ} (hμ : 0 ≤ μ) (hx : 0 < x) (h : x ≤ y) : U1 μ x ≤ U1 μ y :=
  le_of_deriv_nonneg (convex_Ioi (0 : ℝ)) (fun z hz => hasDerivAt_U1 μ hz)
    (fun z hz => U2_nonneg hμ hz) hx (hx.trans_le h) h

lemma U2_anti {μ x y : ℝ} (hμ : 0 ≤ μ) (hx : 0 < x) (h : x ≤ y) : U2 μ y ≤ U2 μ x := by
  have := le_of_deriv_nonneg (convex_Ioi (0 : ℝ)) (fun z hz => (hasDerivAt_U2 μ hz).neg)
    (fun z hz => neg_nonneg.2 (U3_nonpos hμ hz)) hx (hx.trans_le h) h
  simpa using this

lemma U3_mono {μ x y : ℝ} (hμ : 0 ≤ μ) (hx : 0 < x) (h : x ≤ y) : U3 μ x ≤ U3 μ y := by
  rw [U3, U3, neg_le_neg_iff]
  have : Real.exp (-(μ * y)) ≤ Real.exp (-(μ * x)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h hμ))
  gcongr

/-- To the left of `x` the second Taylor polynomial is a lower bound. -/
lemma taylor_left {μ x y : ℝ} (hμ : 0 ≤ μ) (hy : 0 < y) (h : y ≤ x) :
    U μ x + U1 μ x * (y - x) + U2 μ x * (y - x) ^ 2 / 2 ≤ U μ y := by
  have hs : Convex ℝ (Set.Ioc 0 x) := convex_Ioc _ _
  have hx : 0 < x := hy.trans_le h
  have h1 : ∀ z ∈ Set.Ioc 0 x, U1 μ z ≤ U1 μ x + U2 μ x * (z - x) := by
    intro z hz
    have := le_of_deriv_nonneg (f := fun z => U1 μ z - U2 μ x * z) hs
      (fun z hz => (hasDerivAt_U1 μ hz.1).sub ((hasDerivAt_id z).const_mul (U2 μ x)))
      (fun z hz => by simpa using U2_anti hμ hz.1 hz.2) hz ⟨hx, le_rfl⟩ hz.2
    beta_reduce at this
    linarith
  have h2 := le_of_deriv_nonneg
    (f := fun z => -(U μ z - U1 μ x * z - U2 μ x * (z - x) ^ 2 / 2)) hs
    (fun z hz => (((hasDerivAt_U μ hz.1).sub ((hasDerivAt_id z).const_mul (U1 μ x))).sub
      ((((hasDerivAt_id z).sub_const x).pow 2).const_mul (U2 μ x) |>.div_const 2)).neg)
    (fun z hz => by have := h1 z hz; simp; linarith) (show y ∈ _ from ⟨hy, h⟩) ⟨hx, le_rfl⟩ h
  simp at h2
  linarith

/-- To the right of `x` there is a cubic error. -/
lemma taylor_right {μ x y r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) (hrx : r ≤ x) (h : x ≤ y) :
    U μ x + U1 μ x * (y - x) + U2 μ x * (y - x) ^ 2 / 2 + U3 μ r * (y - x) ^ 3 / 6 ≤ U μ y := by
  have hx : 0 < x := hr.trans_le hrx
  have hs : Convex ℝ (Set.Ici x) := convex_Ici _
  have pos : ∀ z ∈ Set.Ici x, 0 < z := fun z hz => hx.trans_le hz
  have hxs : x ∈ Set.Ici x := le_refl x
  have h1 : ∀ z ∈ Set.Ici x, U2 μ x + U3 μ r * (z - x) ≤ U2 μ z := by
    intro z hz
    have := le_of_deriv_nonneg (f := fun z => U2 μ z - U3 μ r * z) hs
      (fun z hz => (hasDerivAt_U2 μ (pos z hz)).sub ((hasDerivAt_id z).const_mul (U3 μ r)))
      (fun z hz => by simpa using U3_mono hμ hr (hrx.trans hz)) hxs hz hz
    beta_reduce at this
    linarith
  have h2 : ∀ z ∈ Set.Ici x, U1 μ x + U2 μ x * (z - x) + U3 μ r * (z - x) ^ 2 / 2 ≤ U1 μ z := by
    intro z hz
    have := le_of_deriv_nonneg (f := fun z => U1 μ z - U2 μ x * z - U3 μ r * (z - x) ^ 2 / 2) hs
      (fun z hz => ((hasDerivAt_U1 μ (pos z hz)).sub ((hasDerivAt_id z).const_mul (U2 μ x))).sub
        ((((hasDerivAt_id z).sub_const x).pow 2).const_mul (U3 μ r) |>.div_const 2))
      (fun z hz => by have := h1 z hz; simp; linarith) hxs hz hz
    simp at this
    linarith
  have := le_of_deriv_nonneg
    (f := fun z => U μ z - U1 μ x * z - U2 μ x * (z - x) ^ 2 / 2 - U3 μ r * (z - x) ^ 3 / 6) hs
    (fun z hz => (((hasDerivAt_U μ (pos z hz)).sub ((hasDerivAt_id z).const_mul (U1 μ x))).sub
      ((((hasDerivAt_id z).sub_const x).pow 2).const_mul (U2 μ x) |>.div_const 2)).sub
      ((((hasDerivAt_id z).sub_const x).pow 3).const_mul (U3 μ r) |>.div_const 6))
    (fun z hz => by have := h2 z hz; simp; linarith) hxs h h
  simp at this
  linarith

/-- To the right of `x` the first Taylor polynomial is a lower bound. -/
lemma taylor_convex {μ x y : ℝ} (hμ : 0 ≤ μ) (hx : 0 < x) (h : x ≤ y) :
    U μ x + U1 μ x * (y - x) ≤ U μ y := by
  have := le_of_deriv_nonneg (f := fun z => U μ z - U1 μ x * z) (convex_Ici x)
    (fun z hz => (hasDerivAt_U μ (hx.trans_le hz)).sub ((hasDerivAt_id z).const_mul (U1 μ x)))
    (fun z hz => by simpa using U1_mono hμ hx hz) (le_refl x : x ∈ Set.Ici x) h h
  beta_reduce at this
  linarith

/-- A lower bound with an error of third order in `g` and of second order in `e`. -/
lemma taylor_split {μ x r g e : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) (hrx : r ≤ x) (hy : 0 < x + g + e) :
    U μ x + U1 μ x * (g + e) + U2 μ x * (g + e) ^ 2 / 2 - 2 * (U2 μ r - U3 μ r) * (e ^ 2 + |g| ^ 3)
      ≤ U μ (x + g + e) := by
  have hx : 0 < x := hr.trans_le hrx
  have b2 := U2_anti hμ hr hrx
  have b2' := U2_nonneg hμ hx
  have b3 := U3_nonpos hμ hr
  have hg3 : 0 ≤ |g| ^ 3 := by positivity
  have he2 := sq_nonneg e
  have hC : 0 ≤ 2 * (U2 μ r - U3 μ r) * (e ^ 2 + |g| ^ 3) := by
    have : 0 ≤ U2 μ r - U3 μ r := by linarith
    positivity
  have e1 : x + g + e - x = g + e := by ring
  rcases le_total (x + g + e) x with h | h
  · have := taylor_left hμ hy h
    rw [e1] at this
    linarith
  · have hD : 0 ≤ g + e := by linarith
    rcases le_total e |g| with h1 | h1
    · have := taylor_right hμ hr hrx h
      rw [e1] at this
      have h2 : (g + e) ^ 3 ≤ (2 * |g|) ^ 3 := by
        gcongr
        linarith [le_abs_self g]
      have h3 : -U3 μ r * (g + e) ^ 3 ≤ -U3 μ r * (2 * |g|) ^ 3 :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : 0 ≤ U2 μ r * (e ^ 2 + |g| ^ 3) := by
        have : 0 ≤ U2 μ r := b2'.trans b2
        positivity
      have h5 : 0 ≤ -U3 μ r * e ^ 2 := mul_nonneg (by linarith) he2
      have h6 : 0 ≤ -U3 μ r * |g| ^ 3 := mul_nonneg (by linarith) hg3
      nlinarith
    · have := taylor_convex hμ hx h
      rw [e1] at this
      have h2 : (g + e) ^ 2 ≤ (2 * e) ^ 2 := by
        gcongr
        linarith [le_abs_self g]
      have h3 : U2 μ x * (g + e) ^ 2 ≤ U2 μ r * (2 * e) ^ 2 :=
        mul_le_mul b2 h2 (sq_nonneg _) (b2'.trans b2)
      have h4 : 0 ≤ U2 μ r * |g| ^ 3 := mul_nonneg (b2'.trans b2) hg3
      have h5 : 0 ≤ -U3 μ r * (e ^ 2 + |g| ^ 3) := mul_nonneg (by linarith) (by positivity)
      nlinarith

/-- **One step.** If `y ≤ x + 3δ/x + √2 w + e`, then `U y` is at least `(1 + μ²δ) U x` plus terms which
are linear in `w` and in `w² - δ`, up to an error. The point `y > 0` may be arbitrarily close to `0`. -/
theorem one_step {μ r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y δ w e : ℝ, r ≤ x → 0 < y →
    0 ≤ δ → 0 ≤ e → y ≤ x + 3 * δ / x + √2 * w + e →
    (1 + μ ^ 2 * δ) * U μ x + √2 * U1 μ x * w + U2 μ x * (w ^ 2 - δ)
      - C * (e + |w| * δ + |w| * e + e ^ 2 + |w| ^ 3 + δ ^ 3) ≤ U μ y := by
  set A := -U1 μ r with hA
  set B := U2 μ r with hB
  set C0 := 2 * (U2 μ r - U3 μ r) with hC0
  have hA0 : 0 ≤ A := neg_nonneg.2 (U1_nonpos hμ hr)
  have hB0 : 0 ≤ B := U2_nonneg hμ hr
  have hC00 : 0 ≤ C0 := by have := U3_nonpos hμ hr; linarith
  refine ⟨A + 6 * B / r + 2 * B + C0 + 32 * C0 + 108 * C0 / r ^ 3, by positivity, ?_⟩
  intro x y δ w e hrx hy hδ he hyx
  have hx : 0 < x := hr.trans_le hrx
  set p := 3 * δ / x with hp
  have hp0 : 0 ≤ p := by positivity
  have hpr : p ≤ 3 * δ / r := by rw [hp]; gcongr
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s2' : √2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have s0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have h1 : U μ (x + (p + √2 * w) + e) ≤ U μ y := U_anti hμ hy (by linarith)
  have h2 := taylor_split (g := p + √2 * w) (e := e) hμ hr hrx (by linarith)
  have a1 : -A ≤ U1 μ x := by rw [hA, neg_neg]; exact U1_mono hμ hr hrx
  have b1 : U2 μ x ≤ B := U2_anti hμ hr hrx
  have b0 : 0 ≤ U2 μ x := U2_nonneg hμ hx
  have hgen : μ ^ 2 * δ * U μ x ≤ U1 μ x * p + U2 μ x * δ := by
    have h := generator_U μ hx
    have h' : 0 ≤ μ / x ^ 3 * Real.exp (-(μ * x)) := by positivity
    have : U1 μ x * p + U2 μ x * δ = δ * (U2 μ x + 3 / x * U1 μ x) := by rw [hp]; ring
    rw [this, h]
    nlinarith [mul_nonneg hδ h']
  have w0 := abs_nonneg w
  have t1 : -(A * e) ≤ U1 μ x * e := by nlinarith
  have t2 : -(6 * B / r * (|w| * δ)) ≤ U2 μ x * (√2 * p * w) := by
    have : |U2 μ x * (√2 * p * w)| ≤ B * (2 * (3 * δ / r) * |w|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg s0, abs_of_nonneg hp0]
      gcongr
    have e : B * (2 * (3 * δ / r) * |w|) = 6 * B / r * (|w| * δ) := by ring
    rw [e] at this
    exact (abs_le.1 this).1
  have t3 : -(2 * B * (|w| * e)) ≤ U2 μ x * (√2 * w * e) := by
    have : |U2 μ x * (√2 * w * e)| ≤ B * (2 * |w| * e) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg s0, abs_of_nonneg he]
      gcongr
    have e' : B * (2 * |w| * e) = 2 * B * (|w| * e) := by ring
    rw [e'] at this
    exact (abs_le.1 this).1
  have t4 : |p + √2 * w| ^ 3 ≤ 108 / r ^ 3 * δ ^ 3 + 32 * |w| ^ 3 := by
    have h3 : |p + √2 * w| ≤ 3 * δ / r + 2 * |w| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hp0, abs_of_nonneg s0]
      gcongr
    have h4 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 3 ≤ 4 * a ^ 3 + 4 * b ^ 3 := by
      intro a b ha hb
      nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]
    calc |p + √2 * w| ^ 3 ≤ (3 * δ / r + 2 * |w|) ^ 3 := by gcongr
      _ ≤ 4 * (3 * δ / r) ^ 3 + 4 * (2 * |w|) ^ 3 := h4 _ _ (by positivity) (by positivity)
      _ = 108 / r ^ 3 * δ ^ 3 + 32 * |w| ^ 3 := by ring
  have t5 : U2 μ x * (p + √2 * w + e) ^ 2 / 2 = U2 μ x * w ^ 2 + U2 μ x * (√2 * p * w)
      + U2 μ x * (√2 * w * e) + U2 μ x * (p ^ 2 + e ^ 2 + 2 * p * e) / 2 := by
    linear_combination U2 μ x * w ^ 2 / 2 * s2
  have t6 : 0 ≤ U2 μ x * (p ^ 2 + e ^ 2 + 2 * p * e) / 2 := by positivity
  have t7 := mul_le_mul_of_nonneg_left t4 hC00
  have r1 : 0 ≤ A * (|w| * δ + |w| * e + e ^ 2 + |w| ^ 3 + δ ^ 3) := by positivity
  have r2 : 0 ≤ 6 * B / r * (e + |w| * e + e ^ 2 + |w| ^ 3 + δ ^ 3) := by positivity
  have r3 : 0 ≤ 2 * B * (e + |w| * δ + e ^ 2 + |w| ^ 3 + δ ^ 3) := by positivity
  have r4 : 0 ≤ C0 * (e + |w| * δ + |w| * e + |w| ^ 3 + δ ^ 3) := by positivity
  have r5 : 0 ≤ 32 * C0 * (e + |w| * δ + |w| * e + e ^ 2 + δ ^ 3) := by positivity
  have r6 : 0 ≤ 108 * C0 / r ^ 3 * (e + |w| * δ + |w| * e + e ^ 2 + |w| ^ 3) := by positivity
  have e7 : C0 * (108 / r ^ 3 * δ ^ 3 + 32 * |w| ^ 3)
      = 108 * C0 / r ^ 3 * δ ^ 3 + 32 * C0 * |w| ^ 3 := by ring
  rw [e7] at t7
  rw [show x + (p + √2 * w) + e = x + (p + √2 * w) + e from rfl] at h2
  linarith

end ConicalMedianAndCriticalBlowup
