module
public import SKMFresh

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}

abbrev Code (m l : ℕ) := Fin (l+1) → Finset (Fin m)
abbrev Wind (m l : ℕ) := Fin l × Finset (Fin m)

def keyAt (p : ReplicaPanel m) (k l : ℕ) (i : Fin m) : Code m l :=
  fun j => meetClass i (level k (j.val+1)) p

def keySub (p : ReplicaPanel n) (e : Fin m → Fin n) : ReplicaPanel m :=
  fun z => p (e z.1,e z.2)

theorem key_as_cluster (x : ReplicaTape) (k l : ℕ) (i : Fin m) (j : Fin (l+1)) :
    keyAt (firstPanel m x) k l i j = cluster x k j i := by
  apply Finset.ext
  intro u
  rw [keyAt,meet_mem,cluster_mem,eq_comm]
  rfl

theorem key_together (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support) (k l : ℕ) (i j : Fin m) :
    keyAt (firstPanel m x) k l i = keyAt (firstPanel m x) k l j ↔
      i = j ∨ level k (l+1) ≤ (x (i,j)).val := by
  have a (u : Fin (l+1)) : keyAt (firstPanel m x) k l i u = keyAt (firstPanel m x) k l j u ↔
      i = j ∨ level k (u.val+1) ≤ (x (i,j)).val := by
    rw [key_as_cluster,key_as_cluster,cluster_eq hg hb s hx,mesh_slice]
  exact ⟨fun h => (a (Fin.last l)).mp (congrFun h _),fun h => funext fun u =>
    (a u).mpr (h.imp_right fun b => (level_mono k (Nat.succ_le_succ (Nat.le_of_lt_succ u.isLt))).trans b)⟩

theorem key_count (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support) (k l : ℕ) (i : Fin m) :
    copies (keyAt (firstPanel m x) k l) (keyAt (firstPanel m x) k l i) =
      (rowClass i {z | level k (l+1) ≤ z.val} (firstPanel m x)).card + 1 := by
  rw [← meet_size,copies]
  congr 1
  apply Finset.ext
  intro j
  rw [Finset.mem_filter,meet_mem,eq_comm (a:=keyAt _ _ _ j),key_together hg hb s hx,eq_comm (a:=i)]
  simp [firstPanel,subPanel]

theorem key_pull {p : ReplicaPanel n} {e : Fin m → Fin n} (he : Function.Injective e)
    (k l : ℕ) (i u : Fin m) (j : Fin (l+1)) :
    e u ∈ keyAt p k l (e i) j ↔ u ∈ keyAt (keySub p e) k l i j := by
  simp only [keyAt,meet_mem,he.eq_iff,keySub]

-- REPORTS
end SK
end
end
#check SK.key_as_cluster
#print axioms SK.key_as_cluster
#check SK.key_together
#print axioms SK.key_together
#check SK.key_count
#print axioms SK.key_count
#check SK.key_pull
#print axioms SK.key_pull
