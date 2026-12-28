import IU1712CommonBatch
/-! The assertion about actual filters, keeping the two internal graph
representations and the common tables available as part of the result. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion Uniform
variable {M D L V T E J₀ J₁ a s v O : ZFSet.{u}}
variable {P Q : InternalForcing M} {G : Set P.Conditions} {H : Set Q.Conditions}

structure UniformOperations (B : GroundZF M) (P : InternalForcing M)
    (G : Set P.Conditions) (L v : ZFSet.{u}) : Prop where
  ordinary : UniformTables B P G .ordinary L {∅}
  forest : UniformTables B P G .forest L {∅}
  valency : UniformTables B P G .valency L v
  bipartite : UniformTables B P G .bipartite L v

theorem uniform {B : GroundZF M} (lm : L ∈ M) (g : Generic P G)
    (op : GraphOperations B P G L v) : UniformOperations B P G L v :=
  ⟨uniform_tables lm g op.ordinary,uniform_tables lm g op.forest,
    uniform_tables lm g op.valency,uniform_tables lm g op.bipartite⟩

/-- Joint conclusion for a single pair of filters, including properness,
cardinals and cofinalities, common continuum, SCH, cofinal failures and
the two different valency minima. -/
def Result (B : GroundZF M) (h : Hyp M D L) (b : V ∈ M)
    (left : Table M D L V ∅ T E J₀) (right : Table M D L V D T E J₁)
    (a O : ZFSet.{u}) (P Q : InternalForcing M) (G : Set P.Conditions) (H : Set Q.Conditions) :=
  Realized B h b left O P G ∧ Realized B h b right O Q H ∧
  ∃ s ∈ M, Comparison B P Q G H a D L V s ∧
    GraphOperations B P G L {∅} ∧ GraphOperations B Q H L s ∧
    Rosters B P G L {∅} ∧ Rosters B Q H L s ∧
    UniformOperations B P G L {∅} ∧ UniformOperations B Q H L s

theorem result {B : GroundZF M} (z : Collect.CollectionZF M) (ac : ∀ X ∈ M, Indexed M X)
    (t : Target M a L) {h : Hyp M D L} {b : V ∈ M}
    {left : Table M D L V ∅ T E J₀} {right : Table M D L V D T E J₁}
    (inf : ¬ FiniteOrdinal D)
    (l : Realized B h b left O P G) (r : Realized B h b right O Q H) :
    Result B h b left right a O P Q G H := by
  obtain ⟨_,_,s,sm,m,x,y,x',y'⟩ := assemble z ac t inf l r
  exact ⟨l,r,_,sm,m,x,y,x',y',uniform t.bound l.1 x,uniform t.bound r.1 y⟩

/-- The two genuine extensions, from one prescribed internal sequence. -/
def Witnesses (B : GroundZF M) (h : Hyp M D L) (b : V ∈ M) (a : ZFSet.{u}) :=
  ∃ T E O, Digits O ∧ ∃ J₀ J₁, ∃ l : Table M D L V ∅ T E J₀, ∃ r : Table M D L V D T E J₁,
  ∃ P Q : InternalForcing M, DenseDisplay B h.index b l.selected.1 P ∧
    DenseDisplay B h.index b r.selected.1 Q ∧
    ∃ G : Set P.Conditions, ∃ H : Set Q.Conditions, Result B h b l r a O P Q G H

end IU1712.Pairing
end
