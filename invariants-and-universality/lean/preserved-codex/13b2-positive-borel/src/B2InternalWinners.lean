import B2TableWinners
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

variable {I : V.obj → Prop}

def insideTableWin (V : ZFCModel.{0}) (I : V.obj → Prop) (R : V.obj) :=
  (∃ T, I T ∧ ∀ x y, I x → I y → V.mem x (C V) → V.mem y (C V) →
    playsTable V false T y x → V.atPair R x y) ∨
  ∃ T, I T ∧ ∀ x y, I x → I y → V.mem x (C V) → V.mem y (C V) →
    playsTable V true T x y → ¬V.atPair R x y

theorem readsStock.turns (h : readsStock V I Q H) (p : V.Product (C V) (C V) Q)
    (d : ∀ t, V.mem t T → ∃ n u, V.mem n V.omega ∧ V.mem u (C V) ∧ t = V.ordered n u) :
    I T := by
  apply h.games
  intro t m
  obtain ⟨n,u,i,j,rfl⟩ := d _ m
  exact (p _).mpr ⟨_,_,(V.laws.power_spec _ _).mpr (V.omega_ord.1 _ i),j,rfl⟩

theorem readsStock.table (h : readsStock V I Q H) (p : V.Product (C V) (C V) Q) :
    insideTableWin V I R ↔ IU13B2.Dyadic.InternalTree.Loom.won V R := by
  constructor
  · intro w
    apply tableDetermined.iff_won.mp
    rcases w with ⟨T,_,e⟩|⟨T,_,e⟩
    · exact .inl ⟨T,fun _ _ i j => e _ _ (h.reals _ i) (h.reals _ j) i j⟩
    exact .inr ⟨T,fun _ _ i j => e _ _ (h.reals _ i) (h.reals _ j) i j⟩
  rintro (⟨f,b,v⟩|⟨f,b,v⟩)
  · obtain ⟨T,l,k⟩ := causalTable.rows (r := false) b
    refine .inl ⟨T,h.turns p l,?_⟩
    intro x y _ _ i j s
    rw [s.unique (k _ j) i (b.1.2 _ j).1]
    exact v y j
  obtain ⟨T,l,k⟩ := causalTable.rows (r := true) b
  refine .inr ⟨T,h.turns p l,?_⟩
  intro x y _ _ i j s
  rw [s.unique (k _ i) j (b.1.2 _ i).1]
  exact v x i

end IU13B2.Dyadic.InternalTree.Loom
