import LoomVisible
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

def Positive (V : ZFCModel.{0}) (π r n : V.obj) :=
  MarkedBit V π r V.empty V.empty V.empty n

theorem positive_bit (a : Entry V V.omega (C V) V.empty V.one π k x r)
    (b : V.mem n V.omega) : MarkStem V k x n ↔ Positive V π r n := by
  obtain ⟨_,p,m,s,H,rfl,rfl,l,_,c⟩ := a
  have v := V.laws.infinity.1.1
  unfold Positive
  rw [c _ _ _ _ v v v b]
  constructor
  · rintro ⟨_,_,_,z,g,i,j⟩
    obtain ⟨rfl,q⟩ := ordered_inj (M := V) g
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) q
    exact .inl ⟨rfl,z,i,j⟩
  rintro (⟨_,z,i,j⟩|⟨q,_⟩)
  · exact ⟨_,_,_,z,rfl,i,j⟩
  exact (V.succ_ne _ q.symm).elim

def Observed (V : ZFCModel.{0}) (ζ : Formula) (π Γ a n : V.obj) (G : Set V.obj) :=
  ∃ p ∈ G, ∃ x m q, V.atPair p a x ∧ V.mem m V.omega ∧ Position V π V.empty V.empty V.empty n m ∧
    q ∈ G ∧ Yes V ζ Γ a x m q

theorem reported {r : E.obj} (l : Grid V π)
    (b : Decoded V e G ζ Γ a x r) (n : V.obj) :
    Positive E (e.j π) r (e.j n) ↔
      ∃ m q, V.mem m V.omega ∧ Position V π V.empty V.empty V.empty n m ∧ q ∈ G ∧ Yes V ζ Γ a x m q := by
  unfold Positive MarkedBit
  rw [←e.zero]
  constructor
  · rintro ⟨m,y,u⟩
    obtain ⟨j,y₀,rfl⟩ := (digit e _).mp ((E.laws.power_spec _ _).mp b.1 _ y)
    obtain ⟨q,d,f⟩ := (b.2 _ y₀).mp y
    exact ⟨j,q,y₀,(position_old e l _ _ _ _ _).mp u,d,f⟩
  rintro ⟨m,q,j,y,u,v⟩
  exact ⟨_,(b.2 _ j).mpr ⟨_,u,v⟩,(position_old e l _ _ _ _ _).mpr y⟩

end IU13B2.Dyadic.InternalTree.Loom
