import Mathlib

/-! # The finite fact about the Clebsch graph
Every set of `k ≥ 6` vertices of the Clebsch graph spans at least `k - 4` edges.
The check is a pruned search evaluated by the Lean kernel (no `native_decide`). -/

namespace BCL

/-- Adjacency in the Clebsch graph on `{0,…,15}` (binary vectors): the difference is one of
`1, 2, 4, 8, 15`. -/
def adjN (i j : ℕ) : Bool :=
  let d := i ^^^ j
  d == 1 || d == 2 || d == 4 || d == 8 || d == 15

theorem adjN_comm (i j : ℕ) : adjN i j = adjN j i := by
  unfold adjN; rw [Nat.xor_comm]

theorem adjN_self (i : ℕ) : adjN i i = false := by
  simp [adjN]

/-- Number of edges spanned by a list of vertices. -/
def eL : List ℕ → ℕ
  | [] => 0
  | v :: L => L.countP (adjN v) + eL L

/-- Pruned search: vertices `n-1, …, 0` are still undecided, `L` is chosen,
`s` is its length and `e` its number of edges. -/
def go : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, s, e => decide (s < 6) || decide (s ≤ e + 4)
  | n + 1, L, s, e =>
      decide (s + (n + 1) ≤ e + 4) || decide (s + (n + 1) < 6) ||
        (go n L s e && go n (n :: L) (s + 1) (L.countP (adjN n) + e))

def build (f : ℕ → Bool) : ℕ → List ℕ → List ℕ
  | 0, L => L
  | n + 1, L => build f n (if f n then n :: L else L)

theorem length_build_le (f : ℕ → Bool) (n : ℕ) :
    ∀ L, (build f n L).length ≤ L.length + n := by
  induction n with
  | zero => intro L; simp [build]
  | succ n ih =>
    intro L
    simp only [build]
    refine (ih _).trans ?_
    split_ifs <;> simp; omega

theorem eL_le_build (f : ℕ → Bool) (n : ℕ) : ∀ L, eL L ≤ eL (build f n L) := by
  induction n with
  | zero => intro L; simp [build]
  | succ n ih =>
    intro L
    simp only [build]
    refine le_trans ?_ (ih _)
    split_ifs <;> simp [eL]

theorem go_sound (f : ℕ → Bool) (n : ℕ) :
    ∀ L, go n L L.length (eL L) = true → 6 ≤ (build f n L).length →
      (build f n L).length ≤ eL (build f n L) + 4 := by
  induction n with
  | zero =>
    intro L h h6
    simp only [go, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [build] at h6 ⊢
    omega
  | succ n ih =>
    intro L h h6
    have h1 := length_build_le f (n + 1) L
    have h2 := eL_le_build f (n + 1) L
    simp only [go, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | ⟨h, h'⟩
    · omega
    · omega
    · simp only [build] at h6 ⊢
      split_ifs at h6 ⊢ with hf
      · exact ih (n :: L) (by simpa [eL] using h') h6
      · exact ih L h h6

theorem go_true : go 16 [] 0 0 = true := by decide +kernel

theorem sum_build (f : ℕ → Bool) (g : ℕ → ℤ) (n : ℕ) :
    ∀ L, ((build f n L).map g).sum
      = (L.map g).sum + ∑ i ∈ Finset.range n, if f i then g i else 0 := by
  induction n with
  | zero => intro L; simp [build]
  | succ n ih =>
    intro L
    simp only [build]
    rw [ih, Finset.sum_range_succ]
    split_ifs <;> simp; ring

/-- The adjacency matrix entries as integers. -/
def aN (i j : ℕ) : ℤ := if adjN i j then 1 else 0

theorem countP_eq (v : ℕ) (L : List ℕ) : (L.countP (adjN v) : ℤ) = (L.map (aN v)).sum := by
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, ← ih]
    unfold aN
    split_ifs <;> push_cast <;> ring

theorem two_eL (L : List ℕ) :
    2 * (eL L : ℤ) = (L.map fun u => (L.map (aN u)).sum).sum := by
  induction L with
  | nil => simp [eL]
  | cons v L ih =>
    have h1 : (L.map fun u => aN u v + (L.map (aN u)).sum).sum
        = (L.map (aN v)).sum + (L.map fun u => (L.map (aN u)).sum).sum := by
      rw [List.sum_map_add]
      congr 2
      exact List.map_congr_left fun u _ => by simp [aN, adjN_comm]
    have h0 : aN v v = 0 := by simp [aN, adjN_self]
    simp only [eL, List.map_cons, List.sum_cons]
    rw [h1, ← ih, h0]
    push_cast
    rw [countP_eq]
    ring

/-- Entries of the adjacency matrix, indexed by `Fin 16`. -/
def a (i j : Fin 16) : ℤ := aN i j

/-- Every vertex set of size `k ≥ 6` spans at least `k - 4` edges (counted twice here). -/
theorem finite_fact (b : Fin 16 → Bool) (h : 6 ≤ ∑ i, (if b i then (1 : ℤ) else 0)) :
    2 * (∑ i, (if b i then (1 : ℤ) else 0)) - 8
      ≤ ∑ i, ∑ j, a i j * (if b i then 1 else 0) * (if b j then 1 else 0) := by
  set f : ℕ → Bool := fun n => if hn : n < 16 then b ⟨n, hn⟩ else false with hf
  have hfb : ∀ i : Fin 16, f i = b i := fun i => by simp [hf]
  have hs : ∀ g : ℕ → ℤ, ((build f 16 []).map g).sum = ∑ i : Fin 16, if b i then g i else 0 := by
    intro g
    rw [sum_build, ← Fin.sum_univ_eq_sum_range (fun i => if f i then g i else 0) 16]
    simp [hfb]
  have hlen : ((build f 16 []).length : ℤ) = ∑ i, (if b i then (1 : ℤ) else 0) := by
    rw [← hs fun _ => 1]; simp
  have hE : 2 * (eL (build f 16 []) : ℤ)
      = ∑ i, ∑ j, a i j * (if b i then 1 else 0) * (if b j then 1 else 0) := by
    rw [two_eL, hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs]
    split_ifs with hi
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [a]
    · simp
  have key := go_sound f 16 [] (by simpa [eL] using go_true) (by zify; rw [hlen]; exact h)
  zify at key
  rw [← hE, ← hlen]
  linarith

end BCL
