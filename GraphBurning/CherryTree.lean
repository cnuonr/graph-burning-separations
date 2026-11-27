module

public import GraphBurning.Model
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-! A root with `m` branches, each ending in a pair of sibling leaves. -/

@[expose] public section

namespace GraphBurning.CherryTree

inductive Vertex (m : ℕ) where
  | root
  | stem (i : Fin m)
  | leaf (i : Fin m) (side : Bool)
  deriving DecidableEq, Fintype

open Vertex

def Adj {m : ℕ} : Vertex m → Vertex m → Prop
  | root, stem _ | stem _, root => True
  | stem i, leaf j _ => i = j
  | leaf i _, stem j => i = j
  | _, _ => False

def graph (m : ℕ) : SimpleGraph (Vertex m) where
  Adj := Adj
  symm := ⟨by intro u v h; cases u <;> cases v <;> simp_all [Adj]⟩
  loopless := ⟨by intro v; cases v <;> simp [Adj]⟩

@[simp] theorem adj_leaf {m} (v : Vertex m) (i : Fin m) (b : Bool) :
    (graph m).Adj v (leaf i b) ↔ v = stem i := by
  cases v <;> simp [graph, Adj]

theorem root_stem_adj {m} (i : Fin m) : (graph m).Adj root (stem i) := by trivial

theorem root_ball {m} (v : Vertex m) : Within (graph m) 2 root v := by
  cases v with
  | root => exact within_self _ _ _
  | stem i => exact Within.mono _ (within_edge _ (root_stem_adj i)) (by decide)
  | leaf i b =>
    exact Within.append _ (within_edge _ (root_stem_adj i))
      (within_edge _ ((adj_leaf _ i b).mpr rfl))

theorem connected (m : ℕ) : (graph m).Connected := by
  have reach (v : Vertex m) : (graph m).Reachable root v := ⟨(root_ball v).choose⟩
  let _ : Nonempty (Vertex m) := ⟨root⟩
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

def depth {m} : Vertex m → ℕ
  | root => 0
  | stem _ => 1
  | leaf _ _ => 2

theorem unit_depth (m : ℕ) : UnitHeight (graph m) depth := by
  intro u v h
  cases u <;> cases v <;> simp_all [graph, Adj, depth]

private def fire {m} (i : Fin m) (j : Fin 3) : Vertex m :=
  if j.val = 0 then leaf i false else if j.val = 1 then stem i else root

theorem burns_three {m : ℕ} (hm : 0 < m) : BurnsIn (graph m) 3 := by
  let i : Fin m := ⟨0,hm⟩
  have hd (a : Fin 3) : depth (fire i a) = 2 - a.val := by
    fin_cases a <;> rfl
  refine ⟨fire i, fun v => ⟨2, root_ball v⟩, ?_⟩
  intro a b _ p
  have ht := height_along_walk _ (unit_depth m) p
  rw [hd,hd] at ht
  have ha := a.isLt
  have hb := b.isLt
  omega

private theorem missed_leaves {m} (hm : 2 ≤ m) (v : Vertex m) :
    ∃ i : Fin m, ∀ b, ¬ Within (graph m) 1 v (leaf i b) := by
  let a : Fin m := ⟨0, by omega⟩
  let z : Fin m := ⟨1, by omega⟩
  have other (j : Fin m) : ∃ i : Fin m, i ≠ j := by
    by_cases hj : j = a
    · refine ⟨z, ?_⟩
      rw [hj]
      exact fun h => Nat.one_ne_zero (congrArg Fin.val h)
    · exact ⟨a, Ne.symm hj⟩
  cases v with
  | root => exact ⟨a, fun b => by simp⟩
  | stem j =>
    obtain ⟨i, hi⟩ := other j
    exact ⟨i, fun b => by simp [Ne.symm hi]⟩
  | leaf j b =>
    obtain ⟨i, hi⟩ := other j
    exact ⟨i, fun c => by simp [Ne.symm hi]⟩

theorem burning_eq_three {m : ℕ} (hm : 2 ≤ m) : burningNumber (graph m) = 3 := by
  apply least_eq (burns_three (by omega : 0 < m))
  intro k hk
  by_contra! small
  obtain ⟨c, cover, _⟩ := hk
  interval_cases k
  · obtain ⟨i,_⟩ := cover root
    exact Fin.elim0 i
  · obtain ⟨i,miss⟩ := missed_leaves hm (c 0)
    obtain ⟨j,hj⟩ := cover (leaf i false)
    fin_cases j
    exact miss false (Within.mono _ hj (by decide))
  · obtain ⟨i,miss⟩ := missed_leaves hm (c 1)
    have forced (b : Bool) : c 0 = leaf i b := by
      obtain ⟨j,hj⟩ := cover (leaf i b)
      fin_cases j
      · exact (within_zero_iff _).mp hj
      · exact (miss b hj).elim
    have absurd := (forced false).symm.trans (forced true)
    cases absurd

def branch {m} : Vertex m → Option (Fin m)
  | root => none
  | stem i | leaf i _ => some i

/-- If a branch has no seed, its two leaves remain unobserved in every round. -/
theorem locked_pair {m} (S : Finset (Vertex m)) (i : Fin m)
    (empty_branch : ∀ v ∈ S, branch v ≠ some i) :
    ∀ t b, leaf i b ∉ observed (graph m) S t := by
  intro t
  induction t with
  | zero =>
    intro b h
    rcases h with hs | ⟨u,hu,adj⟩
    · exact empty_branch _ hs rfl
    · obtain rfl := (adj_leaf _ _ _).mp adj
      exact empty_branch _ hu rfl
  | succ t ih =>
    intro b h
    rcases h with already | ⟨u,_,adj,unique⟩
    · exact ih b already
    · obtain rfl := (adj_leaf _ _ _).mp adj
      have ne : leaf i (!b) ≠ leaf i b := by cases b <;> simp
      exact ih (!b) (unique (leaf i (!b)) (by exact rfl) ne)

theorem seed_lower {m} {S : Finset (Vertex m)} (hS : PowerDominating (graph m) S) :
    m ≤ S.card := by
  classical
  have hit (i : Fin m) : ∃ v ∈ S, branch v = some i := by
    by_contra! nohit
    obtain ⟨t,ht⟩ := hS (leaf i false)
    exact locked_pair S i nohit t false ht
  have sub : Finset.univ.image (some : Fin m → Option (Fin m)) ⊆ S.image branch := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr (hit i)
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (Option.some_injective _)] at count
  simpa using count.trans (Finset.card_image_le (f := branch) (s := S))

theorem power_eq {m : ℕ} (hm : 0 < m) : powerDominationNumber (graph m) = m := by
  classical
  let S := Finset.univ.image (stem : Fin m → Vertex m)
  have mem (i : Fin m) : stem i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  apply least_eq
  · refine ⟨S,?_,?_⟩
    · have inj : Function.Injective (stem : Fin m → Vertex m) := by
        intro i j h
        simpa using h
      simp [S, Finset.card_image_of_injective _ inj]
    · intro v
      refine ⟨0,?_⟩
      cases v with
      | root =>
        let i : Fin m := ⟨0,hm⟩
        exact Or.inr ⟨stem i, mem i, by trivial⟩
      | stem i => exact Or.inl (mem i)
      | leaf i b => exact Or.inr ⟨stem i, mem i, by exact rfl⟩
  · rintro j ⟨S,hcard,hS⟩
    exact hcard ▸ seed_lower hS

private def vertices (m : ℕ) : Unit ⊕ (Fin m × Option Bool) ≃ Vertex m where
  toFun
    | .inl _ => root
    | .inr (i,none) => stem i
    | .inr (i,some b) => leaf i b
  invFun
    | root => .inl ()
    | stem i => .inr (i,none)
    | leaf i b => .inr (i,some b)
  left_inv := by
    rintro (u | ⟨i,b⟩)
    · cases u; rfl
    · cases b <;> rfl
  right_inv := by intro v; cases v <;> rfl

theorem order (m : ℕ) : Fintype.card (Vertex m) = 3*m+1 := by
  rw [← Fintype.card_congr (vertices m)]
  simp
  omega

open scoped Sym2

/-- Each non-root vertex names the edge joining it to its parent. -/
private def edgeOf {m} : Fin m × Option Bool → (graph m).edgeSet
  | (i,none) => ⟨s(root,stem i), root_stem_adj i⟩
  | (i,some b) => ⟨s(stem i,leaf i b), (adj_leaf (stem i) i b).mpr rfl⟩

private theorem edge_hit {m} (u v : Vertex m) (h : (graph m).Adj u v) :
    ∃ q, (edgeOf q).val = s(u,v) := by
  cases u <;> cases v <;> simp [graph,Adj] at h
  case root.stem i => exact ⟨(i,none),rfl⟩
  case stem.root i => exact ⟨(i,none),by simp [edgeOf]⟩
  case stem.leaf i j b => subst j; exact ⟨(i,some b),rfl⟩
  case leaf.stem i b j => subst j; exact ⟨(i,some b),by simp [edgeOf]⟩

theorem isTree (m : ℕ) : (graph m).IsTree := by
  have inj : Function.Injective (edgeOf (m := m)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have ev := congrArg Subtype.val eq
    clear eq
    cases a <;> cases b <;> simp_all [edgeOf]
  have surj : Function.Surjective (edgeOf (m := m)) := by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨q,h⟩ := edge_hit u v he
      exact ⟨q,Subtype.ext h⟩
  have ce := Nat.card_congr (Equiv.ofBijective _ ⟨inj,surj⟩)
  have ci : Nat.card (Fin m × Option Bool) = 3*m := by
    rw [Nat.card_eq_fintype_card]
    simp
    omega
  apply (SimpleGraph.isTree_iff_connected_and_card (G := graph m)).mpr
  refine ⟨connected m,?_⟩
  rw [← ce,ci,Nat.card_eq_fintype_card,order]

end GraphBurning.CherryTree
