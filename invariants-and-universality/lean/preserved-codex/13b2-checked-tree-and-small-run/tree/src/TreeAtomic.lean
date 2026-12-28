import TreeTableMaster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

def Offer (V : ZFCModel.{0}) (E p a y i : V.obj) :=
  ∃ b t, i = V.ordered b t ∧ V.atPair E p t ∧ V.atPair y b t ∧ Bisim V E p a b

def Seek (V : ZFCModel.{0}) (E p a y : V.obj) := ∃ i, Offer V E p a y i

def Deny (V : ZFCModel.{0}) (E p a y : V.obj) :=
  ∀ r, V.atPair E r p → ¬ Seek V E r a y

def RejectChild (V : ZFCModel.{0}) (E p x y i : V.obj) :=
  ∃ a t, i = V.ordered a t ∧ V.atPair E p t ∧ V.atPair x a t ∧ Deny V E p a y

def Breaks (V : ZFCModel.{0}) (E p x y : V.obj) := ∃ i, RejectChild V E p x y i

def Test (V : ZFCModel.{0}) (E p x y : V.obj) :=
  Seek V E p x y ∨ Deny V E p x y

def Fork (V : ZFCModel.{0}) (E p x y : V.obj) :=
  Bisim V E p x y ∨ Breaks V E p x y ∨ Breaks V E p y x

theorem dOffer (V : ZFCModel.{0}) (E p a y i : Nat) :
    V.D (fun g => Offer V (g E) (g p) (g a) (g y) (g i)) := by
  unfold Offer
  repeat first | apply dBisim | apply D.some | apply D.both | apply D.atPair | apply D.orderedEq

theorem dSeek (V : ZFCModel.{0}) (E p a y : Nat) :
    V.D (fun g => Seek V (g E) (g p) (g a) (g y)) := by
  unfold Seek
  apply D.some
  apply dOffer

theorem dRejectChild (V : ZFCModel.{0}) (E p x y i : Nat) :
    V.D (fun g => RejectChild V (g E) (g p) (g x) (g y) (g i)) := by
  unfold RejectChild Deny
  repeat first | apply dSeek | apply D.some | apply D.both | apply D.atPair | apply D.orderedEq
               | apply D.every | apply D.neg | apply D.imp

theorem dTest (V : ZFCModel.{0}) (E p x y : Nat) :
    V.D (fun g => Test V (g E) (g p) (g x) (g y)) := by
  unfold Test Deny
  repeat first | apply dSeek | apply D.either | apply D.atPair | apply D.every | apply D.neg | apply D.imp

theorem dFork (V : ZFCModel.{0}) (E p x y : Nat) :
    V.D (fun g => Fork V (g E) (g p) (g x) (g y)) := by
  unfold Fork Breaks
  repeat first | apply dBisim | apply dRejectChild | apply D.some | apply D.either

theorem seek_iff (v : Valid V p) :
    Seek V (pres V).edges p x y ↔ InName (first V) p x y := by
  constructor
  · rintro ⟨_,b,t,_,e,h,k⟩
    exact ⟨b,⟨t,((pres V).edge _ _).mp e,h⟩,(match_iff (pres V) v).mp k⟩
  rintro ⟨b,⟨t,l,h⟩,k⟩
  exact ⟨_,b,t,rfl,((pres V).edge _ _).mpr l,h,(match_iff (pres V) v).mpr k⟩

theorem forward_of (n : ¬∃ q, Refines (first V) q p ∧ Breaks V (pres V).edges q x y) :
    IU11121.Forcing.Forward (first V) (Bisim V (pres V).edges) p x y := by
  rintro q a l ⟨t,k,b⟩
  have e : ∃ r, V.atPair (pres V).edges r q ∧ Seek V (pres V).edges r a y := by
    by_contra d
    exact n ⟨_,l,_,a,t,rfl,((pres V).edge _ _).mpr k,b,fun _ u w => d ⟨_,u,w⟩⟩
  obtain ⟨r,w,_,c,j,_,f,g,m⟩ := e
  exact ⟨r,c,((pres V).edge _ _).mp w,⟨_,((pres V).edge _ _).mp f,g⟩,m⟩

theorem fork_decide (x y : V.obj) (v : Valid V p) :
    ∃ q, Refines (first V) q p ∧ Fork V (pres V).edges q x y := by
  by_cases a : ∃ q, Refines (first V) q p ∧ Breaks V (pres V).edges q x y
  · obtain ⟨_,l,t⟩ := a
    exact ⟨_,l,.inr (.inl t)⟩
  by_cases b : ∃ q, Refines (first V) q p ∧ Breaks V (pres V).edges q y x
  · obtain ⟨_,l,t⟩ := b
    exact ⟨_,l,.inr (.inr t)⟩
  exact ⟨_,self v,.inl (IU11121.Extension.close (pres V) v (forward_of a) (forward_of b))⟩

theorem test_decide (x y : V.obj) (v : Valid V p) :
    ∃ q, Refines (first V) q p ∧ Test V (pres V).edges q x y := by
  by_cases a : ∃ q, Refines (first V) q p ∧ Seek V (pres V).edges q x y
  · obtain ⟨_,l,t⟩ := a
    exact ⟨_,l,.inl t⟩
  exact ⟨_,self v,.inr fun _ u w => a ⟨_,((pres V).edge _ _).mp u,w⟩⟩

end IU13B2.Dyadic.InternalTree
