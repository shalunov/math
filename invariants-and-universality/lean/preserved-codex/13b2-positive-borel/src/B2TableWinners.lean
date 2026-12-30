import B2StrategyMap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

def tableDetermined (V : ZFCModel.{0}) (R : V.obj) :=
  (∃ T, ∀ x y, V.mem x (C V) → V.mem y (C V) → playsTable V false T y x → V.atPair R x y) ∨
    ∃ T, ∀ x y, V.mem x (C V) → V.mem y (C V) → playsTable V true T x y → ¬V.atPair R x y

theorem tableDetermined.iff_won : tableDetermined V R ↔ won V R := by
  constructor
  · rintro (⟨T,k⟩|⟨T,k⟩)
    · obtain ⟨f,m,q⟩ := table_realizes V false T
      exact .inl ⟨f,m,fun _ i => k _ _ (m.1.2 _ i).1 i (q _ i)⟩
    obtain ⟨f,m,q⟩ := table_realizes V true T
    exact .inr ⟨f,m,fun _ i => k _ _ i (m.1.2 _ i).1 (q _ i)⟩
  rintro (⟨f,h,q⟩|⟨f,h,q⟩)
  · obtain ⟨T,_,k⟩ := causalTable.rows (r := false) h
    refine .inl ⟨T,?_⟩
    intro x y i j p
    rw [p.unique (k _ j) i (h.1.2 _ j).1]
    exact q y j
  obtain ⟨T,_,k⟩ := causalTable.rows (r := true) h
  refine .inr ⟨T,?_⟩
  intro x y i j p
  rw [p.unique (k _ i) j (h.1.2 _ i).1]
  exact q x i

theorem exact_counterplays (n : ¬won V R) :
    (∀ T, ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧
      playsTable V false T y x ∧ ¬V.atPair R x y) ∧
    (∀ T, ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧
      playsTable V true T x y ∧ V.atPair R x y) := by
  have b := mt tableDetermined.iff_won.mp n
  constructor
  · intro T
    by_contra h
    exact b (.inl ⟨T,fun x y i j p => Classical.byContradiction fun l => h ⟨x,y,i,j,p,l⟩⟩)
  intro T
  by_contra h
  exact b (.inr ⟨T,fun x y i j p l => h ⟨x,y,i,j,p,l⟩⟩)

end IU13B2.Dyadic.InternalTree.Loom
