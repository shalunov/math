import B2InternalWinners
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

variable {I : V.obj → Prop} {r : Bool}

def playsIn (V : ZFCModel.{0}) (I : V.obj → Prop) (r : Bool) (T x y : V.obj) :=
  ∀ n, I n → V.mem n V.omega →
    (V.mem n y ↔ ∃ u, I u ∧ seesPrefix V r n x u ∧ V.atPair T n u)

theorem readsStock.history (h : readsStock V I Q H) (m : V.mem x (C V)) :
    playsIn V I r T x y ↔ playsTable V r T x y := by
  have l (n) (i : V.mem n V.omega) : I n :=
    h.reals _ ((V.laws.power_spec _ _).mpr (V.omega_ord.1 _ i))
  have e (n) : (∃ u, I u ∧ seesPrefix V r n x u ∧ V.atPair T n u) ↔
      tableBit V r T n x := by
    exact ⟨fun ⟨u,_,s,b⟩ => ⟨u,s,b⟩,fun ⟨u,s,b⟩ => ⟨u,h.reals _ (s.bound m),s,b⟩⟩
  exact ⟨fun p n i => (p n (l _ i) i).trans (e _),fun p n _ i => (p n i).trans (e _).symm⟩

def cutDetermined (V : ZFCModel.{0}) (I : V.obj → Prop) (R : V.obj) :=
  (∃ T, I T ∧ ∀ x y, I x → I y → V.mem x (C V) → V.mem y (C V) →
    playsIn V I false T y x → V.atPair R x y) ∨
  ∃ T, I T ∧ ∀ x y, I x → I y → V.mem x (C V) → V.mem y (C V) →
    playsIn V I true T x y → ¬V.atPair R x y

theorem cutDetermined.iff_won (h : readsStock V I Q H) (p : V.Product (C V) (C V) Q) :
    cutDetermined V I R ↔ won V R := by
  refine Iff.trans ?_ (h.table p)
  constructor
  · rintro (⟨T,d,f⟩|⟨T,d,f⟩)
    · exact .inl ⟨T,d,fun _ _ a b i j s => f _ _ a b i j ((h.history j).mpr s)⟩
    exact .inr ⟨T,d,fun _ _ a b i j s => f _ _ a b i j ((h.history i).mpr s)⟩
  rintro (⟨T,d,f⟩|⟨T,d,f⟩)
  · exact .inl ⟨T,d,fun _ _ a b i j s => f _ _ a b i j ((h.history j).mp s)⟩
  exact .inr ⟨T,d,fun _ _ a b i j s => f _ _ a b i j ((h.history i).mp s)⟩

end IU13B2.Dyadic.InternalTree.Loom
