import BCL.Quadratic

/-! # Blow-ups of the Clebsch graph: edges inside the two parts of a partition -/

open Classical

namespace BCL

/-- The number of edges of `G` with both endpoints in `A`. -/
noncomputable def edgesIn {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card

theorem two_edgesIn {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    2 * (edgesIn G A : ℤ) = ∑ u ∈ A, ∑ v ∈ A, if G.Adj u v then 1 else 0 := by
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ u ∈ A ∧ v ∈ A
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h => G.irrefl h.1⟩ }
  have h1 : H.edgeFinset = G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [H]
  have h2 := H.sum_degrees_eq_twice_card_edges
  have h3 : ∀ u, (H.degree u : ℤ) = if u ∈ A then ∑ v ∈ A, if G.Adj u v then 1 else 0 else 0 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    split_ifs with hu
    · rw [Finset.sum_boole]
      congr 2
      ext v
      simp [H, hu, and_comm]
    · simp [H, hu]
  unfold edgesIn
  rw [← h1]
  have h4 : (∑ u, (H.degree u : ℤ)) = 2 * (H.edgeFinset.card : ℤ) := by exact_mod_cast h2
  rw [← h4, Finset.sum_congr rfl fun u _ => h3 u, Finset.sum_ite_mem, Finset.univ_inter]

/-- The Clebsch graph on `Fin 16`. -/
def clebsch : SimpleGraph (Fin 16) where
  Adj i j := adjN i j = true
  symm := ⟨fun i j h => by rw [adjN_comm]; exact h⟩
  loopless := ⟨fun i h => by simp [adjN_self] at h⟩

theorem clebsch_no_triangle :
    ∀ i j k : Fin 16, ¬ (adjN i j = true ∧ adjN i k = true ∧ adjN j k = true) := by
  decide +kernel

section
variable {V : Type*} [Fintype V] (c : V → Fin 16)

/-- The blow-up: two points are adjacent when their classes are adjacent. -/
def blow : SimpleGraph V := clebsch.comap c

omit [Fintype V] in
theorem blow_cliqueFree : (blow c).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, h1, h2, h3, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  exact clebsch_no_triangle (c u) (c v) (c w) ⟨h1, h2, h3⟩

/-- Number of points of `A` in class `i`. -/
def cnt (A : Finset V) (i : Fin 16) : ℤ := ((A.filter fun v => c v = i).card : ℤ)

omit [Fintype V] in
theorem sum_class (A : Finset V) (f : Fin 16 → ℤ) :
    ∑ v ∈ A, f (c v) = ∑ i, cnt c A i * f i := by
  rw [← Finset.sum_fiberwise A c]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f i) fun v hv => by rw [(Finset.mem_filter.1 hv).2]]
  simp [cnt]

theorem two_edgesIn_blow (A : Finset V) :
    2 * (edgesIn (blow c) A : ℤ) = B (cnt c A) (cnt c A) := by
  rw [two_edgesIn]
  have : ∀ u v, (if (blow c).Adj u v then (1 : ℤ) else 0) = a (c u) (c v) := by
    intro u v; unfold a aN; exact if_congr Iff.rfl rfl rfl
  simp only [this]
  rw [sum_class c A fun i => ∑ v ∈ A, a i (c v)]
  unfold B
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_class c A fun j => a i j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype V] in
theorem sum_cnt (A : Finset V) : ∑ i, cnt c A i = A.card := by
  have := sum_class c A fun _ => 1
  simpa using this.symm

variable [DecidableEq V] {c} {m : ℕ} (hc : ∀ i, (Finset.univ.filter fun v => c v = i).card = m)
include hc

theorem cnt_compl (A : Finset V) : cnt c A = (m : ℤ) • (fun _ => 1) + (-1 : ℤ) • cnt c Aᶜ := by
  funext i
  have h : cnt c A i + cnt c Aᶜ i = m := by
    unfold cnt
    rw [← hc i, ← Nat.cast_add, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter disjoint_compl_right), ← Finset.filter_union,
      Finset.union_compl]
  simp; linarith

/-- Total inner edges, expressed by the class counts of the smaller side. -/
theorem total_eq (A : Finset V) :
    (edgesIn (blow c) A : ℤ) + edgesIn (blow c) Aᶜ
      = 40 * m ^ 2 - 5 * m * Aᶜ.card + B (cnt c Aᶜ) (cnt c Aᶜ) := by
  have h1 := two_edgesIn_blow c A
  have h2 := two_edgesIn_blow c Aᶜ
  have h3 : B (fun _ => 1) (cnt c Aᶜ) = 5 * Aᶜ.card := by
    rw [B_comm, ← sum_cnt c Aᶜ, Finset.mul_sum]
    unfold B
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← a_row i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : B (fun _ => 1) (fun _ => 1) = 80 := by simp [B, a_row]
  rw [cnt_compl hc A] at h1
  simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, h3, h4,
    B_comm (cnt c Aᶜ) fun _ => 1] at h1
  linarith

/-- **Lower bound** for every partition whose smaller side has between `6m` and `8m` points. -/
theorem blow_lower (A : Finset V) (h6 : 6 * m ≤ Aᶜ.card) (h8 : Aᶜ.card ≤ 8 * m) :
    (32 * m ^ 2 - 3 * m * Aᶜ.card : ℤ) ≤ edgesIn (blow c) A + edgesIn (blow c) Aᶜ := by
  have hb := lower_bound m (by positivity) _ (cnt c Aᶜ) le_rfl
    (fun i => ⟨by unfold cnt; positivity, by
      unfold cnt; rw [← hc i]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))⟩)
    (by rw [sum_cnt]; exact_mod_cast h6) (by rw [sum_cnt]; exact_mod_cast h8)
  rw [sum_cnt] at hb
  rw [total_eq hc]
  linarith

/-- Every vector of admissible class counts is realised. -/
theorem exists_cnt (x : Fin 16 → ℕ) (hx : ∀ i, x i ≤ m) :
    ∃ A : Finset V, ∀ i, cnt c A i = x i := by
  choose S hS hcard using fun i => Finset.exists_subset_card_eq (show x i ≤
    (Finset.univ.filter fun v => c v = i).card by rw [hc i]; exact hx i)
  refine ⟨Finset.univ.biUnion S, fun i => ?_⟩
  unfold cnt
  rw [← hcard i]
  congr 2
  ext v
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hj⟩, hv⟩
    have := (Finset.mem_filter.1 (hS j hj)).2
    rwa [← hv, this]
  · exact fun hv => ⟨⟨i, hv⟩, (Finset.mem_filter.1 (hS i hv)).2⟩

/-- **The lower bound is attained** for every admissible size. -/
theorem blow_attained (h : ℕ) (h6 : 6 * m ≤ h) (h8 : h ≤ 8 * m) :
    ∃ A : Finset V, Aᶜ.card = h ∧
      (edgesIn (blow c) A + edgesIn (blow c) Aᶜ : ℤ) = 32 * m ^ 2 - 3 * m * h := by
  obtain ⟨p, q, hp, hq, hpq⟩ : ∃ p q : ℕ, p ≤ m ∧ q ≤ m ∧ 6 * m + p + q = h :=
    ⟨min m (h - 6 * m), h - 6 * m - min m (h - 6 * m), by omega, by omega, by omega⟩
  let x : Fin 16 → ℕ := ![m, 0, 0, m, 0, m, m, 0, m, 0, 0, m, 0, p, q, 0]
  have hx : ∀ i, x i ≤ m := by
    intro i; fin_cases i <;> simp [x, hp, hq]
  obtain ⟨S, hS⟩ := exists_cnt hc x hx
  have hS' : cnt c S = fun i => (x i : ℤ) := funext hS
  have hcard : S.card = h := by
    have := sum_cnt c S
    rw [hS'] at this
    simp [x, Fin.sum_univ_succ] at this
    omega
  refine ⟨Sᶜ, by rw [compl_compl, hcard], ?_⟩
  rw [total_eq hc, compl_compl, hcard, hS']
  have : B (fun i => (x i : ℤ)) (fun i => (x i : ℤ)) = 2 * m * (2 * m + p + q) := by
    simp [B, x, Fin.sum_univ_succ, a, aN, adjN]
    ring
  rw [this, ← hpq]
  push_cast
  ring

end

end BCL
