import BCL.Finite

/-! # The minimum of the Clebsch quadratic form on the box `[0,m]^16` with prescribed sum -/

namespace BCL

/-- The symmetric bilinear form of the adjacency matrix. -/
def B (x y : Fin 16 → ℤ) : ℤ := ∑ i, ∑ j, a i j * x i * y j

theorem a_comm (i j : Fin 16) : a i j = a j i := by simp [a, aN, adjN_comm]

theorem a_self (i : Fin 16) : a i i = 0 := by simp [a, aN, adjN_self]

theorem a_nonneg (i j : Fin 16) : 0 ≤ a i j := by unfold a aN; split_ifs <;> simp

theorem a_row (i : Fin 16) : ∑ j, a i j = 5 := by revert i; decide +kernel

theorem B_comm (x y : Fin 16 → ℤ) : B x y = B y x := by
  unfold B
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [a_comm]; ring

theorem B_add_right (x y z : Fin 16 → ℤ) : B x (y + z) = B x y + B x z := by
  simp [B, mul_add, Finset.sum_add_distrib]

theorem B_smul_right (c : ℤ) (x y : Fin 16 → ℤ) : B x (c • y) = c * B x y := by
  simp only [B, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem B_add_left (x y z : Fin 16 → ℤ) : B (x + y) z = B x z + B y z := by
  rw [B_comm, B_add_right, B_comm z, B_comm z]

theorem B_smul_left (c : ℤ) (x y : Fin 16 → ℤ) : B (c • x) y = c * B x y := by
  rw [B_comm, B_smul_right, B_comm]

theorem B_single (i j : Fin 16) : B (Pi.single i 1) (Pi.single j 1) = a i j := by
  simp [B, Pi.single_apply]

/-- Coordinates strictly between `0` and `m`. -/
def partials (m : ℤ) (x : Fin 16 → ℤ) : Finset (Fin 16) :=
  Finset.univ.filter fun i => 0 < x i ∧ x i < m

/-- At most one partially filled class. -/
theorem lower_of_one_partial (m : ℤ) (hm : 0 ≤ m) (x : Fin 16 → ℤ) (p : Fin 16)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ m) (hp : ∀ i, i ≠ p → x i = 0 ∨ x i = m)
    (h6 : 6 * m ≤ ∑ i, x i) (h8 : ∑ i, x i ≤ 8 * m) :
    2 * m * (∑ i, x i - 4 * m) ≤ B x x := by
  rcases hm.eq_or_lt with h0 | hpos
  · subst h0
    have : x = 0 := funext fun i => le_antisymm (hx i).2 (hx i).1
    simp [this, B]
  set b0 : Fin 16 → Bool := fun i => decide (i ≠ p ∧ x i = m) with hb0
  set b1 : Fin 16 → Bool := fun i => decide (i = p ∨ x i = m) with hb1
  set c0 : Fin 16 → ℤ := fun i => if b0 i then 1 else 0 with hc0
  set u : Fin 16 → ℤ := Pi.single p 1 with hu
  have hc1 : (fun i => if b1 i then (1 : ℤ) else 0) = c0 + u := by
    funext i
    by_cases hi : i = p
    · subst hi; simp [hb1, hc0, hb0, hu]
    · simp [hb1, hc0, hb0, hu, hi]
  have hxe : x = m • c0 + x p • u := by
    funext i
    by_cases hi : i = p
    · subst hi; simp [hc0, hb0, hu]
    · rcases hp i hi with h | h
      · have : ¬ (0 : ℤ) = m := hpos.ne
        simp [hc0, hb0, hu, hi, h, this]
      · simp [hc0, hb0, hu, hi, h]
  set k : ℤ := ∑ i, c0 i with hk
  have hsu : ∑ i, u i = 1 := by simp [hu]
  have hsum : ∑ i, x i = m * k + x p := by
    conv_lhs => rw [hxe]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsu, hk, mul_one]
  have huu : B u u = 0 := by rw [hu, B_single, a_self]
  have hBx : B x x = m * ((m - x p) * B c0 c0 + x p * B (c0 + u) (c0 + u)) := by
    conv_lhs => rw [hxe]
    simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, huu, B_comm u c0]
    ring
  have f0 : 6 ≤ k → 2 * k - 8 ≤ B c0 c0 := fun h => finite_fact b0 h
  have f1 : 5 ≤ k → 2 * (k + 1) - 8 ≤ B (c0 + u) (c0 + u) := by
    intro h
    have hs1 : ∑ i, (if b1 i then (1 : ℤ) else 0) = k + 1 := by
      have := congrArg (fun g : Fin 16 → ℤ => ∑ i, g i) hc1
      simp only [Pi.add_apply, Finset.sum_add_distrib, hsu] at this
      exact this
    have h2 := finite_fact b1 (by rw [hs1]; linarith)
    rw [hs1] at h2
    have h3 : (∑ i, ∑ j, a i j * (if b1 i then 1 else 0) * (if b1 j then 1 else 0))
        = B (c0 + u) (c0 + u) := by rw [← hc1]; rfl
    rwa [h3] at h2
  have hl0 := (hx p).1
  have hl1 := (hx p).2
  rw [hsum] at h6 ⊢
  have hk5 : 5 ≤ k := by
    by_contra hcon
    have : k ≤ 4 := by omega
    nlinarith
  have g1 := f1 hk5
  rw [hBx]
  have goal' : 2 * (m * k + x p - 4 * m)
      ≤ (m - x p) * B c0 c0 + x p * B (c0 + u) (c0 + u) := by
    rcases hk5.eq_or_lt with h5 | h5
    · have : x p = m := by rw [← h5] at h6; linarith
      rw [this, ← h5] at *
      nlinarith
    · have g0 := f0 (by omega)
      nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 g0),
        mul_nonneg hl0 (sub_nonneg.2 g1)]
  nlinarith [mul_le_mul_of_nonneg_left goal' hm]

/-- Shifting weight between two classes: `B` is concave in this direction. -/
theorem B_shift (x : Fin 16 → ℤ) (i j : Fin 16) (t : ℤ)
    (ht : t * B x (Pi.single i 1 + (-1 : ℤ) • Pi.single j 1) ≤ 0) :
    B (x + t • (Pi.single i 1 + (-1 : ℤ) • Pi.single j 1))
      (x + t • (Pi.single i 1 + (-1 : ℤ) • Pi.single j 1)) ≤ B x x := by
  set d : Fin 16 → ℤ := Pi.single i 1 + (-1 : ℤ) • Pi.single j 1 with hd
  have hdd : B d d = -2 * a i j := by
    simp only [hd, B_add_left, B_add_right, B_smul_left, B_smul_right, B_single, a_self,
      a_comm j i]
    ring
  have : B (x + t • d) (x + t • d) = B x x + 2 * (t * B x d) + t ^ 2 * B d d := by
    simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, B_comm d x]
    ring
  rw [this, hdd]
  nlinarith [mul_nonneg (sq_nonneg t) (a_nonneg i j)]

/-- The key inequality. -/
theorem lower_bound (m : ℤ) (hm : 0 ≤ m) : ∀ (N : ℕ) (x : Fin 16 → ℤ),
    (partials m x).card ≤ N → (∀ i, 0 ≤ x i ∧ x i ≤ m) →
    6 * m ≤ ∑ i, x i → ∑ i, x i ≤ 8 * m → 2 * m * (∑ i, x i - 4 * m) ≤ B x x := by
  intro N
  induction N with
  | zero =>
    intro x hN hx h6 h8
    refine lower_of_one_partial m hm x 0 hx (fun i _ => ?_) h6 h8
    have : i ∉ partials m x := by
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hN)]; simp
    simp only [partials, Finset.mem_filter, Finset.mem_univ, true_and] at this
    have := hx i
    omega
  | succ N ih =>
    intro x hN hx h6 h8
    by_cases hone : (partials m x).card ≤ 1
    · obtain ⟨p, hp⟩ : ∃ p, ∀ i, i ≠ p → i ∉ partials m x := by
        rcases (partials m x).eq_empty_or_nonempty with h | ⟨p, hp⟩
        · exact ⟨0, fun i _ => by simp [h]⟩
        · exact ⟨p, fun i hi hmem => hi (Finset.card_le_one.1 hone i hmem p hp)⟩
      refine lower_of_one_partial m hm x p hx (fun i hi => ?_) h6 h8
      have := hp i hi
      simp only [partials, Finset.mem_filter, Finset.mem_univ, true_and] at this
      have := hx i
      omega
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (not_le.1 hone)
      simp only [partials, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      set d : Fin 16 → ℤ := Pi.single i 1 + (-1 : ℤ) • Pi.single j 1 with hd
      have hdi : d i = 1 := by simp [hd, hij]
      have hdj : d j = -1 := by simp [hd, hij.symm]
      have hdo : ∀ l, l ≠ i → l ≠ j → d l = 0 := fun l h1 h2 => by simp [hd, h1, h2]
      have hds : ∑ l, d l = 0 := by simp [hd, Finset.sum_add_distrib]
      -- a shift by `t` that keeps the box and fills or empties one of the two classes
      have step : ∀ t : ℤ, t * B x d ≤ 0 → 0 ≤ x i + t → x i + t ≤ m → 0 ≤ x j - t →
          x j - t ≤ m → (x i + t = 0 ∨ x i + t = m ∨ x j - t = 0 ∨ x j - t = m) →
          2 * m * (∑ i, x i - 4 * m) ≤ B x x := by
        intro t ht h1 h2 h3 h4 h5
        set y := x + t • d with hy
        have hyi : y i = x i + t := by simp [hy, hdi]
        have hyj : y j = x j - t := by simp [hy, hdj]; ring
        have hyo : ∀ l, l ≠ i → l ≠ j → y l = x l := fun l h1 h2 => by simp [hy, hdo l h1 h2]
        have hys : ∑ l, y l = ∑ l, x l := by
          simp [hy, Finset.sum_add_distrib, ← Finset.mul_sum, hds]
        have hybox : ∀ l, 0 ≤ y l ∧ y l ≤ m := by
          intro l
          by_cases hli : l = i
          · subst hli; rw [hyi]; exact ⟨h1, h2⟩
          by_cases hlj : l = j
          · subst hlj; rw [hyj]; exact ⟨h3, h4⟩
          rw [hyo l hli hlj]; exact hx l
        have hlt : (partials m y).card < (partials m x).card := by
          refine Finset.card_lt_card ⟨fun l hl => ?_, fun hsub => ?_⟩
          · simp only [partials, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
            by_cases hli : l = i
            · subst hli; exact hi
            by_cases hlj : l = j
            · subst hlj; exact hj
            rwa [hyo l hli hlj] at hl
          · have q1 := @hsub i (by simp [partials, hi])
            have q2 := @hsub j (by simp [partials, hj])
            simp only [partials, Finset.mem_filter, Finset.mem_univ, true_and] at q1 q2
            rw [hyi] at q1
            rw [hyj] at q2
            omega
        have := ih y (by omega) hybox (by rw [hys]; exact h6) (by rw [hys]; exact h8)
        rw [hys] at this
        exact this.trans (B_shift x i j t ht)
      rcases le_total (B x d) 0 with hL | hL
      · refine step (min (m - x i) (x j)) ?_ ?_ ?_ ?_ ?_ ?_
        · exact mul_nonpos_of_nonneg_of_nonpos (by omega) hL
        all_goals omega
      · refine step (-min (x i) (m - x j)) ?_ ?_ ?_ ?_ ?_ ?_
        · exact mul_nonpos_of_nonpos_of_nonneg (by omega) hL
        all_goals omega

end BCL
