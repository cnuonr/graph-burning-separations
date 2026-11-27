module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

/-!
Finite simple graphs, graph burning, the Slater number and power domination.
Ignitions are indexed in reverse chronological order: fire `i` has radius `i`
at the final round. The separation condition rules out igniting a vertex that
had already burned in an earlier round.
-/

@[expose] public section

namespace GraphBurning

variable {V : Type*} (G : SimpleGraph V)

/-- A walk of at most `r` edges, including the zero-edge walk. -/
def Within (r : ℕ) (u v : V) : Prop :=
  ∃ p : G.Walk u v, p.length ≤ r

theorem within_self (r : ℕ) (v : V) : Within G r v v :=
  ⟨.nil, Nat.zero_le _⟩

theorem within_edge {u v : V} (h : G.Adj u v) : Within G 1 u v :=
  ⟨.cons h .nil, by simp⟩

theorem Within.mono {r s : ℕ} {u v : V} (h : Within G r u v) (hrs : r ≤ s) :
    Within G s u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, hp.trans hrs⟩

theorem Within.reverse {r : ℕ} {u v : V} (h : Within G r u v) : Within G r v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

theorem Within.append {r s : ℕ} {u v w : V} (a : Within G r u v) (b : Within G s v w) :
    Within G (r+s) u w := by
  obtain ⟨p, hp⟩ := a
  obtain ⟨q, hq⟩ := b
  exact ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩

@[simp] theorem within_zero_iff {u v : V} : Within G 0 u v ↔ u = v := by
  constructor
  · rintro ⟨p,hp⟩
    cases p with
    | nil => rfl
    | cons e q => simp at hp
  · rintro rfl
    exact within_self G 0 _

@[simp] theorem within_one_iff {u v : V} : Within G 1 u v ↔ u = v ∨ G.Adj u v := by
  constructor
  · rintro ⟨p,hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons e q =>
      have hz : q.length ≤ 0 := by simpa using hp
      obtain rfl := (within_zero_iff G).mp ⟨q,hz⟩
      exact Or.inr e
  · rintro (rfl | h)
    · exact within_self G 1 _
    · exact within_edge G h

def BurnsIn (rounds : ℕ) : Prop :=
  ∃ c : Fin rounds → V,
    (∀ v, ∃ i, Within G i.val (c i) v) ∧
    (∀ i j, i < j → ∀ p : G.Walk (c i) (c j), j.val - i.val ≤ p.length)

noncomputable def burningNumber : ℕ := sInf {k : ℕ | BurnsIn G k}

/-- A graph edge increases an integer-valued height by at most one. -/
def UnitHeight (h : V → ℕ) : Prop := ∀ ⦃u v⦄, G.Adj u v → h u ≤ h v + 1

theorem height_along_walk {h : V → ℕ} (step : UnitHeight G h) {u v : V}
    (p : G.Walk u v) : h u ≤ h v + p.length := by
  induction p with
  | nil => simp
  | cons e q ih =>
    have he := step e
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem sum_odd_widths (k : ℕ) : (∑ i : Fin k, (2*i.val + 1)) = k*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- A fire of radius `i` reaches at most `2*i+1` distinct heights. -/
theorem height_count_le_square [Fintype V] {h : V → ℕ} (step : UnitHeight G h)
    {k : ℕ} (burn : BurnsIn G k) : (Finset.univ.image h).card ≤ k*k := by
  classical
  obtain ⟨c,cover,_⟩ := burn
  let span (i : Fin k) := Finset.Icc (h (c i) - i.val) (h (c i) + i.val)
  have sub : Finset.univ.image h ⊆ Finset.univ.biUnion span := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i,p,hp⟩ := cover v
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _, Finset.mem_Icc.mpr ⟨?_,?_⟩⟩
    · have ha := height_along_walk G step p
      omega
    · have hb := height_along_walk G step p.reverse
      simp only [SimpleGraph.Walk.length_reverse] at hb
      omega
  calc
    _ ≤ (Finset.univ.biUnion span).card := Finset.card_le_card sub
    _ ≤ ∑ i : Fin k, (span i).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin k, (2*i.val+1) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [span, Nat.card_Icc]
      omega
    _ = _ := sum_odd_widths k

/-- The largest sum of `k` degrees is equivalently the largest sum taken over
sets of `k` distinct vertices. We add one to each selected degree. -/
def SlaterWitness [Fintype V] [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ Fintype.card V ≤ ∑ v ∈ S, (G.degree v + 1)

noncomputable def slaterNumber [Fintype V] [DecidableRel G.Adj] : ℕ :=
  sInf {k : ℕ | SlaterWitness G k}

/-- After the initial closed-neighbourhood step, an observed vertex with only
one unobserved neighbour can observe that neighbour. -/
def observed (S : Finset V) : ℕ → Set V
  | 0 => {v | v ∈ S ∨ ∃ u ∈ S, G.Adj u v}
  | t+1 =>
    let A := observed S t
    {v | v ∈ A ∨ ∃ u ∈ A, G.Adj u v ∧ ∀ w, G.Adj u w → w ≠ v → w ∈ A}

def PowerDominating (S : Finset V) : Prop := ∀ v, ∃ t, v ∈ observed G S t

noncomputable def powerDominationNumber : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ PowerDominating G S}

/-- A reusable way to identify the least feasible natural number. -/
theorem least_eq {P : ℕ → Prop} {k : ℕ} (attained : P k) (lower : ∀ j, P j → k ≤ j) :
    sInf {j : ℕ | P j} = k := by
  apply le_antisymm
  · exact Nat.sInf_le attained
  · exact le_csInf ⟨k, attained⟩ (fun j hj => lower j hj)

end GraphBurning
