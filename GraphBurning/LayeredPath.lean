module

public import GraphBurning.Model
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.IntervalCases

/-! A path on `n` levels, with `n` extra false twins at level one. -/

@[expose] public section

namespace GraphBurning.LayeredPath

abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n

def height {n} : Vertex n → ℕ
  | .inl i => i.val
  | .inr _ => 1

def graph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj u v := height u + 1 = height v ∨ height v + 1 = height u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro v; omega⟩

instance (n : ℕ) : DecidableRel (graph n).Adj := fun u v =>
  inferInstanceAs (Decidable (height u + 1 = height v ∨ height v + 1 = height u))

theorem unit_height (n : ℕ) : UnitHeight (graph n) height := by
  rintro u v (h | h) <;> omega

theorem bipartite (n : ℕ) : (graph n).IsBipartite := by
  let color (v : Vertex n) : Fin 2 := ⟨height v % 2, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro u v adj same
  have parity : height u % 2 = height v % 2 := congrArg Fin.val same
  rcases adj with edge | edge <;> omega

theorem height_lt {n} (hn : 2 ≤ n) (v : Vertex n) : height v < n := by
  cases v with
  | inl i => exact i.isLt
  | inr i => exact hn

private theorem unique_level {n} {u v : Vertex n} (h : height u = height v)
    (hs : height u ≠ 1) : u = v := by
  cases u with
  | inl a =>
    cases v with
    | inl b => exact congrArg Sum.inl (Fin.ext h)
    | inr b => exact (hs h).elim
  | inr a => exact (hs rfl).elim

/-- Between distinct levels there is a walk of exactly the height difference. -/
private theorem ascend {n} (d : ℕ) :
    ∀ u v : Vertex n, height v = height u + d + 1 → height v < n →
      Within (graph n) (d+1) u v := by
  induction d with
  | zero =>
    intro u v h _
    exact within_edge _ (Or.inl (by omega))
  | succ d ih =>
    intro u v h hv
    let mid : Vertex n := .inl ⟨height u + 1, by omega⟩
    have hm : height mid = height u + 1 := rfl
    have first : Within (graph n) 1 u mid := within_edge _ (Or.inl hm.symm)
    have rest := ih mid v (by omega) hv
    exact Within.mono _ (Within.append _ first rest) (by omega)

private theorem up {n} (hn : 2 ≤ n) {u v : Vertex n} (lt : height u < height v) :
    Within (graph n) (height v - height u) u v := by
  have walk := ascend (height v - height u - 1) u v (by omega) (height_lt hn v)
  exact Within.mono _ walk (by omega)

theorem ball_from_unique_level {n} (hn : 2 ≤ n) {u v : Vertex n} {r : ℕ}
    (hs : height u ≠ 1) (lo : height u ≤ height v + r) (hi : height v ≤ height u + r) :
    Within (graph n) r u v := by
  rcases lt_trichotomy (height u) (height v) with lt | eq | gt
  · exact Within.mono _ (up hn lt) (by omega)
  · obtain rfl := unique_level eq hs
    exact within_self _ _ _
  · exact Within.mono _ (Within.reverse _ (up hn gt)) (by omega)

theorem connected {n : ℕ} (hn : 2 ≤ n) : (graph n).Connected := by
  let base : Vertex n := .inl ⟨0, by omega⟩
  have hb : height base = 0 := rfl
  have reach (v : Vertex n) : (graph n).Reachable base v := by
    have hv := height_lt hn v
    have h : Within (graph n) n base v := ball_from_unique_level hn (by omega) (by omega) (by omega)
    exact ⟨h.choose⟩
  let _ : Nonempty (Vertex n) := ⟨base⟩
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

theorem height_count {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.image (height (n := n))).card = n := by
  have eq : Finset.univ.image (height (n := n)) = Finset.range n := by
    ext t
    constructor
    · intro h
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (height_lt hn v)
    · intro h
      exact Finset.mem_image.mpr ⟨Sum.inl ⟨t,Finset.mem_range.mp h⟩,Finset.mem_univ _,rfl⟩
  simp [eq]

private def center {k : ℕ} (i : Fin k) : Vertex (k*k) :=
  .inl ⟨i.val*(i.val+1), calc
    i.val*(i.val+1) ≤ i.val*k := Nat.mul_le_mul_left _ i.isLt
    _ < k*k := Nat.mul_lt_mul_of_pos_right i.isLt (by have := i.isLt; omega)⟩

private theorem center_height {k} (i : Fin k) : height (center i) = i.val*i.val+i.val := by
  change i.val*(i.val+1) = _
  ring

private theorem center_unique {k} (i : Fin k) : height (center i) ≠ 1 := by
  change i.val*(i.val+1) ≠ 1
  by_cases h : i.val = 0
  · simp [h]
  · have large := Nat.mul_le_mul (by omega : 1 ≤ i.val) (by omega : 2 ≤ i.val+1)
    omega

/-- The radius-`i` fire covers levels `i²,…,(i+1)²−1`. -/
theorem burns_square {k : ℕ} (hk : 2 ≤ k) : BurnsIn (graph (k*k)) k := by
  have hn : 2 ≤ k*k := by
    have h := Nat.mul_le_mul hk hk
    omega
  refine ⟨center,?_,?_⟩
  · intro v
    let j := (height v).sqrt
    let i : Fin k := ⟨j, Nat.sqrt_lt.mpr (height_lt hn v)⟩
    have hi : i.val = j := rfl
    have low : j*j ≤ height v := Nat.sqrt_le _
    have high : height v < (j+1)*(j+1) := Nat.lt_succ_sqrt _
    have sq : (j+1)*(j+1) = j*j + 2*j + 1 := by ring
    have hc : height (center i) = j*j+j := by simpa only [hi] using center_height i
    rw [sq] at high
    refine ⟨i, ball_from_unique_level hn (center_unique i) ?_ ?_⟩ <;> rw [hc,hi] <;> omega
  · intro i j hij walk
    have diff := height_along_walk _ (unit_height _) walk.reverse
    simp only [SimpleGraph.Walk.length_reverse,center_height] at diff
    have hle : i.val ≤ j.val := Nat.le_of_lt hij
    have squares := Nat.mul_le_mul hle hle
    omega

theorem burning_square {k : ℕ} (hk : 2 ≤ k) : burningNumber (graph (k*k)) = k := by
  apply least_eq (burns_square hk)
  intro j hj
  have hn : 2 ≤ k*k := by have h := Nat.mul_le_mul hk hk; omega
  have count := height_count_le_square _ (unit_height _) hj
  rw [height_count hn] at count
  exact Nat.mul_self_le_mul_self_iff.mp count

private theorem degree_hub {n} {v : Vertex n} (h : height v = 0 ∨ height v = 2) :
    n ≤ (graph n).degree v := by
  let extras := Finset.univ.image (Sum.inr : Fin n → Vertex n)
  have sub : extras ⊆ (graph n).neighborFinset v := by
    intro w hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
    apply (SimpleGraph.mem_neighborFinset _ _ _).mpr
    change height v + 1 = 1 ∨ 1 + 1 = height v
    omega
  have count := Finset.card_le_card sub
  simpa [extras, Finset.card_image_of_injective _ Sum.inr_injective] using count

private theorem single_insufficient {n} (hn : 4 ≤ n) (v : Vertex n) :
    (graph n).degree v + 1 < Fintype.card (Vertex n) := by
  classical
  obtain ⟨w, hw, nonadj⟩ : ∃ w : Vertex n, w ≠ v ∧ ¬ (graph n).Adj v w := by
    by_cases low : height v ≤ 1
    · let w : Vertex n := .inl ⟨3,by omega⟩
      have h : height w = 3 := rfl
      refine ⟨w, fun eq => ?_, ?_⟩
      · rw [eq] at h
        omega
      · change ¬ (height v + 1 = height w ∨ height w + 1 = height v)
        omega
    · let w : Vertex n := .inl ⟨0,by omega⟩
      have h : height w = 0 := rfl
      refine ⟨w, fun eq => ?_, ?_⟩
      · rw [eq] at h
        omega
      · change ¬ (height v + 1 = height w ∨ height w + 1 = height v)
        omega
  let N := (graph n).neighborFinset v
  have miss : w ∉ insert v N := by simp [N,hw,nonadj]
  have sub : insert v N ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
    intro eq
    exact miss (eq ▸ Finset.mem_univ w)
  have cnt := Finset.card_lt_card sub
  simpa [N, Finset.card_insert_of_notMem] using cnt

theorem slater_eq_two {n : ℕ} (hn : 4 ≤ n) : slaterNumber (graph n) = 2 := by
  classical
  let a : Vertex n := .inl ⟨0,by omega⟩
  let b : Vertex n := .inl ⟨2,by omega⟩
  have ha : height a = 0 := rfl
  have hb : height b = 2 := rfl
  have ne : a ≠ b := by intro h; rw [h] at ha; omega
  apply least_eq
  · refine ⟨{a,b}, by simp [ne], ?_⟩
    have da := degree_hub (Or.inl ha)
    have db := degree_hub (Or.inr hb)
    simp [Vertex,ne]
    omega
  · rintro j ⟨S,card,cap⟩
    by_contra! small
    interval_cases j
    · obtain rfl := Finset.card_eq_zero.mp card
      simp [Vertex] at cap
      omega
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp card
      have lt := single_insufficient hn v
      simp only [Finset.sum_singleton] at cap
      omega

end GraphBurning.LayeredPath
