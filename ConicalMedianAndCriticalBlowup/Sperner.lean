import Mathlib

/-! # Sperner's lemma and the Knaster–Kuratowski–Mazurkiewicz theorem for a triangle

The triangle of side `K` is the set of the points `(i, j)` with `i + j ≤ K`. The corner `(K, 0)` has
the colour `0`, the corner `(0, K)` the colour `1` and the corner `(0, 0)` the colour `2`. -/

open Finset Filter Topology

namespace ConicalMedianAndCriticalBlowup

/-- The indicator, modulo two, of an edge whose ends have the colours `0` and `1`. -/
def edge (a b : Fin 3) : ZMod 2 := if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1 else 0

lemma edge_triangle : ∀ a b c : Fin 3, ¬ (∀ k, k = a ∨ k = b ∨ k = c) →
    edge a b + edge b c + edge a c = 0 := by decide

/-- A path from the colour `0` to the colour `1` which avoids the colour `2` has an odd number of
edges with the colours `0` and `1`. -/
lemma sum_edge_path (g : ℕ → Fin 3) (h0 : g 0 = 0) :
    ∀ n, (∀ i ≤ n, g i ≠ 2) → ∑ i ∈ range n, edge (g i) (g (i + 1)) = if g n = 1 then 1 else 0 := by
  intro n
  induction n with
  | zero => intro _; simp [h0]
  | succ n ih =>
    intro h
    rw [sum_range_succ, ih fun i hi => h i (by omega)]
    have h1 := h n (by omega)
    have h2 := h (n + 1) le_rfl
    revert h1 h2
    generalize g n = a
    generalize g (n + 1) = b
    revert a b
    decide

/-- **Sperner's lemma** for the triangle of side `K`. -/
theorem sperner_triangle (K : ℕ) (c : ℕ → ℕ → Fin 3) (h0 : c K 0 = 0) (h1 : c 0 K = 1)
    (bottom : ∀ i ≤ K, c i 0 ≠ 1) (left : ∀ j ≤ K, c 0 j ≠ 0)
    (hyp : ∀ i j, i + j = K → c i j ≠ 2) :
    ∃ i j, (i + j + 1 ≤ K ∧ ∀ k, k = c i j ∨ k = c (i + 1) j ∨ k = c i (j + 1)) ∨
      (i + j + 2 ≤ K ∧ ∀ k, k = c (i + 1) (j + 1) ∨ k = c (i + 1) j ∨ k = c i (j + 1)) := by
  by_contra hcon
  push Not at hcon
  have up : ∀ i j, i + j + 1 ≤ K →
      edge (c i j) (c (i + 1) j) + edge (c (i + 1) j) (c i (j + 1)) + edge (c i j) (c i (j + 1)) = 0 := by
    intro i j h
    refine edge_triangle _ _ _ fun hk => ?_
    obtain ⟨k, hk'⟩ := (hcon i j).1 h
    rcases hk k with h | h | h
    exacts [hk'.1 h, hk'.2.1 h, hk'.2.2 h]
  have down : ∀ i j, i + j + 2 ≤ K →
      edge (c i (j + 1)) (c (i + 1) (j + 1)) + edge (c (i + 1) j) (c i (j + 1))
        + edge (c (i + 1) j) (c (i + 1) (j + 1)) = 0 := by
    intro i j h
    have := edge_triangle (c (i + 1) j) (c i (j + 1)) (c (i + 1) (j + 1)) fun hk => ?_
    · linear_combination this
    obtain ⟨k, hk'⟩ := (hcon i j).2 h
    rcases hk k with h | h | h
    exacts [hk'.2.1 h, hk'.2.2 h, hk'.1 h]
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  -- a horizontal strip, from the left to the position `n`
  have strip : ∀ j n, n + j + 1 ≤ K →
      ∑ i ∈ range n, edge (c i j) (c (i + 1) j) + edge (c 0 j) (c 0 (j + 1))
        = edge (c n j) (c n (j + 1)) + ∑ i ∈ range n, edge (c i (j + 1)) (c (i + 1) (j + 1)) := by
    intro j n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h
      rw [sum_range_succ, sum_range_succ]
      have a1 := up n j (by omega)
      have a2 := down n j (by omega)
      have a3 := ih (by omega)
      linear_combination a3 + a1 - a2 + two (edge (c (n + 1) j) (c (n + 1) (j + 1)))
        - two (edge (c (n + 1) j) (c (n + 1) (j + 1)))
        - two (edge (c n j) (c n (j + 1))) + two (edge (c n (j + 1)) (c (n + 1) (j + 1)))
        - two (edge (c n (j + 1)) (c (n + 1) (j + 1))) + two (edge (c n j) (c n (j + 1)))
  -- the sum over a horizontal line
  have row : ∀ j < K, ∑ i ∈ range (K - j), edge (c i j) (c (i + 1) j)
      = ∑ i ∈ range (K - (j + 1)), edge (c i (j + 1)) (c (i + 1) (j + 1))
        + edge (c (K - j - 1 + 1) j) (c (K - j - 1) (j + 1)) := by
    intro j hj
    have hl : edge (c 0 j) (c 0 (j + 1)) = 0 := by
      have a := left j (by omega)
      have b := left (j + 1) (by omega)
      simp [edge, a, b]
    have a1 := up (K - j - 1) j (by omega)
    have a3 := strip j (K - j - 1) (by omega)
    rw [show K - j = K - j - 1 + 1 by omega, sum_range_succ, show K - (j + 1) = K - j - 1 by omega]
    rw [hl] at a3
    simp only [Nat.add_sub_cancel]
    linear_combination a3 + a1 - two (edge (c (K - j - 1 + 1) j) (c (K - j - 1) (j + 1)))
  have total : ∀ n ≤ K, ∑ i ∈ range K, edge (c i 0) (c (i + 1) 0)
      = ∑ i ∈ range (K - n), edge (c i n) (c (i + 1) n)
        + ∑ j ∈ range n, edge (c (K - j) j) (c (K - (j + 1)) (j + 1)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h
      rw [ih (by omega), row n (by omega), sum_range_succ, show K - n - 1 + 1 = K - n by omega,
        show K - n - 1 = K - (n + 1) by omega]
      ring
  have h := total K le_rfl
  rw [sum_eq_zero (s := range K) (f := fun i => edge (c i 0) (c (i + 1) 0)) fun i hi => ?_] at h
  · rw [sum_edge_path (fun j => c (K - j) j) (by simpa using h0) K
      fun j hj => hyp _ _ (by omega)] at h
    simp [h1] at h
  · have hi' := mem_range.1 hi
    simp [edge, bottom i (by omega), bottom (i + 1) (by omega)]

/-- **The Knaster–Kuratowski–Mazurkiewicz theorem for a triangle.** Closed sets `F₀, F₁, F₂` such that
the hull of the vertices with indices in `I` is covered by the `F i` with `i ∈ I`, for every `I`,
have a common point in the triangle. -/
theorem kkm_triangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Fin 3 → E)
    (F : Fin 3 → Set E) (hF : ∀ i, IsClosed (F i))
    (hcov : ∀ I : Set (Fin 3), I.Nonempty → convexHull ℝ (V '' I) ⊆ ⋃ i ∈ I, F i) :
    ∃ x ∈ convexHull ℝ (Set.range V), ∀ i, x ∈ F i := by
  classical
  -- the point with the barycentric coordinates `(i, j, K - i - j) / K`
  let co : ℕ → ℕ → ℕ → Fin 3 → ℝ := fun K i j => ![(i : ℝ) / K, (j : ℝ) / K, ((K - i - j : ℕ) : ℝ) / K]
  let p : ℕ → ℕ → ℕ → E := fun K i j => ∑ k, co K i j k • V k
  have co0 : ∀ K i j k, 0 ≤ co K i j k := by
    intro K i j k; fin_cases k <;> simp [co] <;> positivity
  have co1 : ∀ K i j, 0 < K → i + j ≤ K → ∑ k, co K i j k = 1 := by
    intro K i j hK h
    have hK' : (K : ℝ) ≠ 0 := by positivity
    simp only [co, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Nat.sub_sub, Nat.cast_sub h, ← add_div, ← add_div, div_eq_one_iff_eq hK']
    push_cast; ring
  have pmem : ∀ K i j, 0 < K → i + j ≤ K → p K i j ∈ convexHull ℝ (V '' {k | co K i j k ≠ 0}) := by
    intro K i j hK h
    have : p K i j = ∑ k ∈ univ.filter (fun k => co K i j k ≠ 0), co K i j k • V k := by
      simp only [p]
      rw [sum_filter_of_ne]
      intro k _ hk h0
      exact hk (by simp [h0])
    rw [this]
    refine (convex_convexHull ℝ _).sum_mem (fun k _ => co0 K i j k) ?_ fun k hk => ?_
    · rw [← co1 K i j hK h, sum_filter_ne_zero]
    · exact subset_convexHull ℝ _ ⟨k, (mem_filter.1 hk).2, rfl⟩
  have hcol : ∀ K i j, ∃ k, 0 < K → i + j ≤ K → co K i j k ≠ 0 ∧ p K i j ∈ F k := by
    intro K i j
    by_cases h : 0 < K ∧ i + j ≤ K
    · have hne : {k | co K i j k ≠ 0}.Nonempty := by
        by_contra h0
        rw [Set.not_nonempty_iff_eq_empty] at h0
        have : ∀ k, co K i j k = 0 := fun k => by
          by_contra hk
          exact (h0 ▸ (show k ∈ {k | co K i j k ≠ 0} from hk) : k ∈ (∅ : Set (Fin 3)))
        have h1 := co1 K i j h.1 h.2
        simp [this] at h1
      obtain ⟨k, hk, hk'⟩ := Set.mem_iUnion₂.1 (hcov _ hne (pmem K i j h.1 h.2))
      exact ⟨k, fun _ _ => ⟨hk, hk'⟩⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  choose c hc using hcol
  let D : ℝ := ‖V 0‖ + ‖V 1‖ + ‖V 2‖
  -- for every side there are points of the three sets which are close to each other
  have key : ∀ K : ℕ, 0 < K → ∃ x ∈ convexHull ℝ (Set.range V), ∀ k, ∃ y ∈ F k, ‖y - x‖ ≤ 4 * D / K := by
    intro K hK
    have hK' : (K : ℝ) ≠ 0 := by positivity
    have hKp : (0 : ℝ) < K := by positivity
    have hull : ∀ i j, i + j ≤ K → p K i j ∈ convexHull ℝ (Set.range V) := fun i j h =>
      convexHull_mono (Set.image_subset_range _ _) (pmem K i j hK h)
    -- neighbouring points are close
    have near : ∀ i j i' j', i + j ≤ K → i' + j' ≤ K → i ≤ i' + 1 → i' ≤ i + 1 → j ≤ j' + 1 → j' ≤ j + 1 →
        ‖p K i j - p K i' j'‖ ≤ 4 * D / K := by
      intro i j i' j' h h' a1 a2 a3 a4
      have e : p K i j - p K i' j' = ∑ k, (co K i j k - co K i' j' k) • V k := by
        simp only [p, ← sum_sub_distrib, sub_smul]
      rw [e]
      refine (norm_sum_le _ _).trans ?_
      have hb : ∀ k, |co K i j k - co K i' j' k| ≤ 2 / K := by
        have ei : |(i : ℝ) - i'| ≤ 1 := by
          have b1 : (i' : ℝ) ≤ i + 1 := by exact_mod_cast a2
          have b2 : (i : ℝ) ≤ i' + 1 := by exact_mod_cast a1
          rw [abs_le]
          constructor <;> linarith
        have ej : |(j : ℝ) - j'| ≤ 1 := by
          have b1 : (j' : ℝ) ≤ j + 1 := by exact_mod_cast a4
          have b2 : (j : ℝ) ≤ j' + 1 := by exact_mod_cast a3
          rw [abs_le]
          constructor <;> linarith
        intro k
        fin_cases k
        · change |(i : ℝ) / K - (i' : ℝ) / K| ≤ _
          rw [← sub_div, abs_div, abs_of_pos hKp]; gcongr; linarith
        · change |(j : ℝ) / K - (j' : ℝ) / K| ≤ _
          rw [← sub_div, abs_div, abs_of_pos hKp]; gcongr; linarith
        · change |((K - i - j : ℕ) : ℝ) / K - ((K - i' - j' : ℕ) : ℝ) / K| ≤ _
          rw [← sub_div, abs_div, abs_of_pos hKp, Nat.sub_sub, Nat.sub_sub, Nat.cast_sub h,
            Nat.cast_sub h']
          gcongr
          push_cast
          calc |(K : ℝ) - (i + j) - (K - (i' + j'))| = |-((i : ℝ) - i') + -((j : ℝ) - j')| := by ring_nf
            _ ≤ |-((i : ℝ) - i')| + |-((j : ℝ) - j')| := abs_add_le _ _
            _ ≤ 2 := by rw [abs_neg, abs_neg]; linarith
      calc ∑ k, ‖(co K i j k - co K i' j' k) • V k‖ ≤ ∑ k, 2 / K * ‖V k‖ := by
            refine sum_le_sum fun k _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)
        _ = 2 * D / K := by rw [Fin.sum_univ_three]; simp only [D]; ring
        _ ≤ 4 * D / K := by gcongr; norm_num
    obtain ⟨i, j, h | h⟩ := sperner_triangle K (c K)
      (by
        have := (hc K K 0 hK (by omega)).1
        generalize c K K 0 = k at this
        fin_cases k <;> simp_all [co])
      (by
        have := (hc K 0 K hK (by omega)).1
        generalize c K 0 K = k at this
        fin_cases k <;> simp_all [co])
      (fun i hi h1 => by simpa [co, h1] using (hc K i 0 hK (by omega)).1)
      (fun j hj h1 => by simpa [co, h1] using (hc K 0 j hK (by omega)).1)
      (fun i j hij h1 => by
        have := (hc K i j hK (by omega)).1
        rw [h1] at this
        simp [co, show K - i - j = 0 by omega] at this)
    · refine ⟨p K i j, hull i j (by omega), fun k => ?_⟩
      rcases h.2 k with e | e | e
      · exact ⟨_, e ▸ (hc K i j hK (by omega)).2, near _ _ _ _ (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)⟩
      · exact ⟨_, e ▸ (hc K (i + 1) j hK (by omega)).2, near _ _ _ _ (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)⟩
      · exact ⟨_, e ▸ (hc K i (j + 1) hK (by omega)).2, near _ _ _ _ (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)⟩
    · refine ⟨p K (i + 1) j, hull _ j (by omega), fun k => ?_⟩
      rcases h.2 k with e | e | e
      · exact ⟨_, e ▸ (hc K (i + 1) (j + 1) hK (by omega)).2, near _ _ _ _ (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)⟩
      · exact ⟨_, e ▸ (hc K (i + 1) j hK (by omega)).2, near _ _ _ _ (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)⟩
      · exact ⟨_, e ▸ (hc K i (j + 1) hK (by omega)).2, near _ _ _ _ (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega)⟩
  choose x hx hx' using fun n : ℕ => key (n + 1) n.succ_pos
  have comp : IsCompact (convexHull ℝ (Set.range V)) := (Set.finite_range V).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨z, hz, φ, hφ, hlim⟩ := comp.tendsto_subseq hx
  refine ⟨z, hz, fun k => ?_⟩
  choose y hy hy' using fun n => hx' n k
  refine (hF k).mem_of_tendsto (f := fun n => y (φ n)) (b := atTop) ?_ (.of_forall fun n => hy _)
  have h0 : Tendsto (fun n : ℕ => 4 * D / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (4 * D)).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto (fun n => y (φ n) - x (φ n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hy' (φ n)) (h0.comp hφ.tendsto_atTop)
  simpa using h1.add hlim

end ConicalMedianAndCriticalBlowup
