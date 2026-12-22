import BCL.Blowup

/-! # Conjecture 1.4 of Balogh, Clemen and Lidický is false
J. Balogh, F. C. Clemen, B. Lidický, *10 problems for partitions of triangle-free graphs*,
European J. Combin. 121 (2024) 103841; arXiv:2203.15764. -/

open Classical

namespace BCL

/-- The conjectured threshold. -/
noncomputable def threshold (α : ℝ) : ℝ :=
  if 2 - √2 ≤ α then (2 * α - 1) / 4 else (1 - α) ^ 2 / 4

/-- Conjecture 1.4 for one value of `α`: for every `β` above the threshold, every sufficiently
large graph on `n` vertices in which `e(A) + e(Aᶜ) ≥ β n²` for each `⌊αn⌋`-subset `A`
contains a triangle. -/
def ConjectureAt (α : ℝ) : Prop :=
  ∀ β : ℝ, threshold α < β → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ G : SimpleGraph (Fin n),
    (∀ A : Finset (Fin n), A.card = ⌊α * n⌋₊ →
      β * (n : ℝ) ^ 2 ≤ (edgesIn G A : ℝ) + edgesIn G Aᶜ) →
    ¬ G.CliqueFree 3

/-- Conjecture 1.4. -/
def Conjecture14 : Prop := ∀ α : ℝ, 1 / 2 ≤ α → α ≤ 1 → ConjectureAt α

/-- The class of a point: its residue modulo 16. -/
def cls (m : ℕ) (v : Fin (16 * m)) : Fin 16 := (finProdFinEquiv.symm v).1

theorem cls_card (m : ℕ) (i : Fin 16) :
    (Finset.univ.filter fun v => cls m v = i).card = m := by
  have : (Finset.univ.filter fun v => cls m v = i)
      = (Finset.univ : Finset (Fin m)).map
        ⟨fun j => finProdFinEquiv (i, j), fun j k h =>
          (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩ := by
    ext v
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨(finProdFinEquiv.symm v).2, Finset.mem_univ _, ?_⟩
      rw [← h]
      exact finProdFinEquiv.apply_symm_apply v
    · rintro ⟨j, -, rfl⟩
      exact ⟨Finset.mem_univ _, congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The uniform blow-up of the Clebsch graph on `16m` points. -/
def graph (m : ℕ) : SimpleGraph (Fin (16 * m)) := blow (cls m)

theorem graph_cliqueFree (m : ℕ) : (graph m).CliqueFree 3 := blow_cliqueFree _

/-- **Exact minimum.** If `8m ≤ k ≤ 10m`, the minimum of `e(A) + e(Aᶜ)` over the `k`-subsets of
the blow-up on `16m` points is `3mk - 16m²`. -/
theorem graph_min (m k : ℕ) (h8 : 8 * m ≤ k) (h10 : k ≤ 10 * m) :
    (∀ A : Finset (Fin (16 * m)), A.card = k →
      (3 * m * k - 16 * m ^ 2 : ℤ) ≤ edgesIn (graph m) A + edgesIn (graph m) Aᶜ) ∧
    ∃ A : Finset (Fin (16 * m)), A.card = k ∧
      (edgesIn (graph m) A + edgesIn (graph m) Aᶜ : ℤ) = 3 * m * k - 16 * m ^ 2 := by
  constructor
  · intro A hA
    have hcomp : Aᶜ.card = 16 * m - k := by rw [Finset.card_compl, hA, Fintype.card_fin]
    have h := blow_lower (cls_card m) A (by omega) (by omega)
    rw [hcomp, Nat.cast_sub (by omega)] at h
    push_cast at h
    unfold graph
    linarith
  · obtain ⟨A, hA, hE⟩ := blow_attained (cls_card m) (16 * m - k) (by omega) (by omega)
    have hle := Finset.card_le_univ A
    rw [Finset.card_compl, Fintype.card_fin] at hA
    rw [Fintype.card_fin] at hle
    refine ⟨A, by omega, ?_⟩
    rw [Nat.cast_sub (by omega)] at hE
    push_cast at hE
    unfold graph
    linarith

/-- The concrete example: `32r` points, parts of `19r` and `13r` points, minimum `50r²`. -/
theorem example_19_32 (r : ℕ) :
    (∀ A : Finset (Fin (16 * (2 * r))), A.card = 19 * r →
      50 * r ^ 2 ≤ edgesIn (graph (2 * r)) A + edgesIn (graph (2 * r)) Aᶜ) ∧
    ∃ A : Finset (Fin (16 * (2 * r))), A.card = 19 * r ∧
      edgesIn (graph (2 * r)) A + edgesIn (graph (2 * r)) Aᶜ = 50 * r ^ 2 := by
  obtain ⟨h1, A, hA, hE⟩ := graph_min (2 * r) (19 * r) (by omega) (by omega)
  refine ⟨fun A hA => ?_, A, hA, ?_⟩
  · have := h1 A hA
    push_cast at this
    zify
    linarith
  · push_cast at hE
    zify
    linarith

theorem threshold_lt {α : ℝ} (h1 : (11 - √41) / 8 < α) (h2 : α < 3 / 5) :
    threshold α < (3 * α - 1) / 16 := by
  have hs : √41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  have hs0 : 6 < √41 := by
    rw [show (6 : ℝ) = √(6 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold threshold
  split_ifs
  · linarith
  · nlinarith [mul_pos (sub_pos.2 h1) (show 0 < (11 + √41) / 8 - α by linarith)]

/-- **Main theorem.** Conjecture 1.4 fails for every `α` with `(11 - √41)/8 < α < 3/5`. -/
theorem not_conjectureAt {α : ℝ} (h1 : (11 - √41) / 8 < α) (h2 : α < 3 / 5) :
    ¬ ConjectureAt α := by
  intro hconj
  have hs1 : √41 < 7 := by
    rw [show (7 : ℝ) = √(7 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα : 1 / 2 < α := by linarith
  have hgap := threshold_lt h1 h2
  set L : ℝ := (3 * α - 1) / 16 with hL
  obtain ⟨n₀, hn₀⟩ := hconj ((threshold α + L) / 2) (by linarith)
  set δ : ℝ := L - (threshold α + L) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / (256 * δ))
  set m : ℕ := max M (max n₀ 1) with hm
  have hmM : (M : ℝ) ≤ m := by exact_mod_cast le_max_left _ _
  have hmn : n₀ ≤ 16 * m := by
    have : n₀ ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδm : 3 ≤ 256 * δ * m := by
    have := (div_lt_iff₀ (by positivity)).1 (hM.trans_le hmM)
    linarith
  refine hn₀ (16 * m) hmn (graph m) (fun A hA => ?_) (graph_cliqueFree m)
  set k : ℕ := ⌊α * ((16 * m : ℕ) : ℝ)⌋₊ with hk
  have hk8 : 8 * m ≤ k := by
    refine Nat.le_floor ?_
    push_cast
    nlinarith
  have hkle : (k : ℝ) ≤ α * (16 * m) := by
    have := Nat.floor_le (show 0 ≤ α * ((16 * m : ℕ) : ℝ) by positivity)
    rw [← hk] at this
    push_cast at this
    exact this
  have hk10 : k ≤ 10 * m := by
    have : (k : ℝ) ≤ ((10 * m : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hkgt : α * (16 * m) - 1 < k := by
    have := Nat.lt_floor_add_one (α * ((16 * m : ℕ) : ℝ))
    rw [← hk] at this
    push_cast at this
    linarith
  have hlow := (graph_min m k hk8 hk10).1 A hA
  have hlow' : (3 * m * k - 16 * m ^ 2 : ℝ)
      ≤ (edgesIn (graph m) A : ℝ) + edgesIn (graph m) Aᶜ := by exact_mod_cast hlow
  refine le_trans ?_ hlow'
  push_cast
  have e1 : (threshold α + L) / 2 = L - δ := by rw [hδ]; ring
  rw [e1, hL]
  nlinarith [mul_le_mul_of_nonneg_left hkgt.le hm0, mul_le_mul_of_nonneg_left hδm hm0]

/-- Conjecture 1.4 is false. -/
theorem not_conjecture14 : ¬ Conjecture14 := by
  intro h
  have hs0 : 6.4 < √41 := by
    rw [show (6.4 : ℝ) = √(6.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact not_conjectureAt (α := 19 / 32) (by linarith) (by norm_num)
    (h _ (by norm_num) (by norm_num))

end BCL
