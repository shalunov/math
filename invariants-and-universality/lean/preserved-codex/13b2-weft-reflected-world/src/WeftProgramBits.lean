import WeftObservation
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

def QueryBit (V : ZFCModel.{0}) (ζ : Formula) (π Γ a x : V.obj) (G : Set V.obj)
    (z i j n : V.obj) :=
  ∃ m, V.mem m V.omega ∧ Position V π z i j n m ∧ ∃ p ∈ G, Yes V ζ Γ a x m p

theorem query_bit {s : E.obj} (d : Grid V π) (h : Decoded V e G ζ Γ a x s)
    (z i j n : V.obj) :
    MarkedBit E (e.j π) s (e.j z) (e.j i) (e.j j) (e.j n) ↔ QueryBit V ζ π Γ a x G z i j n := by
  constructor
  · rintro ⟨m,l,t⟩
    obtain ⟨q,u,rfl⟩ := (digit e _).mp ((E.laws.power_spec _ _).mp h.1 _ l)
    exact ⟨q,u,(position_old e d _ _ _ _ _).mp t,(h.2 _ u).mp l⟩
  rintro ⟨m,v,w,p⟩
  exact ⟨_,(h.2 _ v).mpr p,(position_old e d _ _ _ _ _).mpr w⟩

def InstructionTest (V : ZFCModel.{0}) (ζ : Formula) (π Γ a x : V.obj) (G : Set V.obj) :=
  (∀ n, V.mem n V.omega → QueryBit V ζ π Γ a x G V.empty V.empty V.empty n →
      Observed V ζ π Γ a n G) ∧
  ∀ i, V.mem i V.omega → ∃ j, V.mem j V.omega ∧
      ¬ ∃ n, V.mem n V.omega ∧ Observed V ζ π Γ a n G ∧ QueryBit V ζ π Γ a x G V.one i j n

theorem program_bits {s t : E.obj} (d : Grid V π) (h : Decoded V e G ζ Γ a x s)
    (t₀ : E.mem t (C E)) (v : ∀ n, V.mem n V.omega → (E.mem (e.j n) t ↔ Observed V ζ π Γ a n G)) :
    Execute E E.omega E.empty E.one (e.j π) s t ↔ InstructionTest V ζ π Γ a x G := by
  have one : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  unfold Execute InstructionTest
  rw [←one,←e.zero]
  have eq (i j) :
      (∃ n, E.mem n t ∧ MarkedBit E (e.j π) s (e.j V.one) (e.j i) (e.j j) n) ↔
        ∃ n, V.mem n V.omega ∧ Observed V ζ π Γ a n G ∧ QueryBit V ζ π Γ a x G V.one i j n := by
    constructor
    · rintro ⟨n,k,l⟩
      obtain ⟨u,u₀,rfl⟩ := (digit e _).mp ((E.laws.power_spec _ _).mp t₀ _ k)
      exact ⟨u,u₀,(v _ u₀).mp k,(query_bit d h _ _ _ _).mp l⟩
    rintro ⟨n,u,w,l⟩
    exact ⟨_,(v _ u).mpr w,(query_bit d h _ _ _ _).mpr l⟩
  constructor
  · rintro ⟨z,b⟩
    refine ⟨fun n u w => (v _ u).mp (z _ ((digit e _).mpr ⟨_,u,rfl⟩)
      ((query_bit d h _ _ _ _).mpr w)),?_⟩
    intro i u
    obtain ⟨j,k,l⟩ := b _ ((digit e _).mpr ⟨_,u,rfl⟩)
    obtain ⟨j,j₀,rfl⟩ := (digit e _).mp k
    exact ⟨j,j₀,fun x => l ((eq _ _).mpr x)⟩
  rintro ⟨z,b⟩
  constructor
  · intro n k l
    obtain ⟨n,n₀,rfl⟩ := (digit e _).mp k
    exact (v _ n₀).mpr (z _ n₀ ((query_bit d h _ _ _ _).mp l))
  intro i k
  obtain ⟨i,i₀,rfl⟩ := (digit e _).mp k
  obtain ⟨j,u,l⟩ := b i i₀
  exact ⟨_,(digit e _).mpr ⟨_,u,rfl⟩,fun x => l ((eq _ _).mp x)⟩

end IU13B2.Dyadic.InternalTree.Loom
