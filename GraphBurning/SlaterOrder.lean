module

public import GraphBurning.Model
public import Mathlib.Data.List.Sort

/-! Agreement with the usual Slater test using the top `k` degrees. -/

@[expose] public section

namespace GraphBurning

private theorem take_gain {V : Type*} (w : V → ℕ) {a : ℕ} {xs : List V}
    (bounded : ∀ x ∈ xs, w x ≤ a) (k : ℕ) :
    (((xs.take (k+1)).map w).sum) ≤ a + ((xs.take k).map w).sum := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => simpa using bounded x (by simp)
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have r := ih (xs := xs) (fun v hv => bounded v (List.mem_cons_of_mem _ hv))
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons]
      omega

private theorem sublist_sum_le_top {V : Type*} (w : V → ℕ) {ys xs : List V}
    (sub : ys.Sublist xs) (descending : xs.Pairwise (fun u v => w v ≤ w u)) :
    (ys.map w).sum ≤ ((xs.take ys.length).map w).sum := by
  induction sub with
  | slnil => simp
  | @cons ys xs x _ ih =>
    have h := List.pairwise_cons.mp descending
    have r := ih h.2
    cases ys with
    | nil => simp
    | cons v vs => simpa using r.trans (take_gain w h.1 vs.length)
  | cons_cons x _ ih =>
    have r := ih (List.pairwise_cons.mp descending).2
    simpa using Nat.add_le_add_left r (w x)

private theorem capacity_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    (∑ v ∈ S, (G.degree v + 1)) = S.card + ∑ v ∈ S, G.degree v := by
  simp [Finset.sum_add_distrib, Nat.add_comm]

/-- For any ordering of all vertices by nonincreasing degree, the `k`-set
test used in the proofs agrees with `k + sum of the k largest degrees ≥ |V|`.
Ties may be ordered arbitrarily. -/
theorem slaterWitness_iff_top_degrees {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {xs : List V} (nd : xs.Nodup) (all : ∀ v, v ∈ xs)
    (desc : xs.Pairwise (fun u v => G.degree v ≤ G.degree u)) {k : ℕ} (hk : k ≤ xs.length) :
    SlaterWitness G k ↔ Fintype.card V ≤ k + ((xs.take k).map (fun v => G.degree v)).sum := by
  classical
  constructor
  · rintro ⟨S, size, enough⟩
    let ys := xs.filter (fun v => decide (v ∈ S))
    have sub : ys.Sublist xs := List.filter_sublist
    have nd' : ys.Nodup := sub.nodup nd
    have chosen : ys.toFinset = S := by ext v; simp [ys,all v]
    have n : ys.length = k := by rw [← List.toFinset_card_of_nodup nd',chosen,size]
    have top := sublist_sum_le_top (fun v => G.degree v) sub desc
    rw [n] at top
    rw [capacity_eq, size, ← chosen, List.sum_toFinset _ nd'] at enough
    exact enough.trans (Nat.add_le_add_left top _)
  · intro enough
    let ys := xs.take k
    have nd' : ys.Nodup := (List.take_sublist k xs).nodup nd
    have n : ys.length = k := by simp [ys, Nat.min_eq_left hk]
    have size : ys.toFinset.card = k := (List.toFinset_card_of_nodup nd').trans n
    refine ⟨ys.toFinset,size,?_⟩
    rw [capacity_eq,size,List.sum_toFinset _ nd']
    exact enough

end GraphBurning
