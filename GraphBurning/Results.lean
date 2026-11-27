module

public import GraphBurning.LayeredPath
public import GraphBurning.CherryTree
public import GraphBurning.SlaterOrder

/-!
Two infinite counterfamilies to entries in the AutoGraphForge normalized
audit table at revision 4d1a8afc99447cacd2328cca20e47b6493e8dbc5.
-/

@[expose] public section

namespace GraphBurning

/-- A connected bipartite graph on `2 k²` vertices with Slater number 2 and burning number `k`. -/
theorem fixed_slater (k : ℕ) (hk : 2 ≤ k) :
    (LayeredPath.graph (k*k)).Connected ∧
    (LayeredPath.graph (k*k)).IsBipartite ∧
    Fintype.card (LayeredPath.Vertex (k*k)) = 2*(k*k) ∧
    slaterNumber (LayeredPath.graph (k*k)) = 2 ∧
    burningNumber (LayeredPath.graph (k*k)) = k := by
  have hn : 4 ≤ k*k := Nat.mul_le_mul hk hk
  refine ⟨LayeredPath.connected (by omega), LayeredPath.bipartite _, ?_, LayeredPath.slater_eq_two hn,
    LayeredPath.burning_square hk⟩
  simp [LayeredPath.Vertex, two_mul]

/-- A tree on `3m+1` vertices with burning number 3 and power domination number `m`. -/
theorem fixed_burning (m : ℕ) (hm : 2 ≤ m) :
    (CherryTree.graph m).IsTree ∧
    Fintype.card (CherryTree.Vertex m) = 3*m + 1 ∧
    burningNumber (CherryTree.graph m) = 3 ∧
    powerDominationNumber (CherryTree.graph m) = m :=
  ⟨CherryTree.isTree m, CherryTree.order m, CherryTree.burning_eq_three hm,
    CherryTree.power_eq (by omega)⟩

/-- Each `k ≥ 4` violates audit row 16 on a nontrivial connected graph. -/
theorem refutes_rank16 (k : ℕ) (hk : 4 ≤ k) :
    (LayeredPath.graph (k*k)).Connected ∧ 2 ≤ Fintype.card (LayeredPath.Vertex (k*k)) ∧
    ¬ burningNumber (LayeredPath.graph (k*k)) ≤ slaterNumber (LayeredPath.graph (k*k)) + 1 := by
  obtain ⟨conn, _, n, sl, burn⟩ := fixed_slater k (by omega)
  have large := Nat.mul_le_mul hk hk
  exact ⟨conn, by omega, by omega⟩

/-- Each `m ≥ 5` violates audit row 54, with the subtraction interpreted in the integers. -/
theorem refutes_rank54 (m : ℕ) (hm : 5 ≤ m) :
    (CherryTree.graph m).Connected ∧ 2 ≤ Fintype.card (CherryTree.Vertex m) ∧
    ¬ (powerDominationNumber (CherryTree.graph m) : ℤ) ≤
      3 * (burningNumber (CherryTree.graph m) : ℤ) - 5 := by
  obtain ⟨tree, n, burn, pd⟩ := fixed_burning m (by omega)
  exact ⟨tree.connected, by omega, by rw [burn,pd]; omega⟩

end GraphBurning
