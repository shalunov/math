import RelayBoundRegistered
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
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem checked_sign_iff (d : Grid V π) :
    checkedSign V V.omega V.empty V.one V.two π z x y (registered V π z) β ↔
      (pairReal V π z x y ↔ β) := by
  unfold checkedSign
  split
  · rename_i h
    constructor
    · rintro ⟨L,K,i,t,F,w,m,b,s,v⟩
      exact (settled_pair (h.restore w) m b s).trans v
    intro j
    obtain ⟨L,K,i,w⟩ := h
    obtain ⟨t,m,b⟩ := join_bits d x y
    obtain ⟨_,_,f⟩ := (saved_iff.mp w).2
    obtain ⟨F,p,_⟩ := solved f K t
    exact ⟨L,K,i,t,F,w.1,m,b,p,(settled_pair w m b p).symm.trans j⟩
  rename_i h
  have t : ¬pairReal V π z x y := fun ⟨_,_,_,w,_⟩ => h ⟨_,_,_,w⟩
  exact ⟨fun j => iff_of_false t j,fun j b => t (j.mpr b)⟩

theorem ciFlag (β : Prop) : codesIn (fun V _ s => V.mem (s 2) (s 0) ↔ β) :=
  ciIff (ciMem 2 0) (ciTruth β)

theorem wiCheckedSign (o a b c π z x y : Nat) (mode β : Prop) :
    witnessed (fun V s => checkedSign V (s o) (s a) (s b) (s c) (s π) (s z) (s x) (s y) mode β) := by
  unfold checkedSign
  by_cases h : mode
  · simp only [ite_eq_left h]
    have v := 
      (ciAnd (ciDeck (o+5) (π+5) (z+5) (a+5) (b+5) (c+5) 4 3 2)
        (ciAnd (ciRealOf 1 (o+5))
          (ciAnd (ciSplitTape (π+5) (a+5) (b+5) (x+5) (y+5) 1)
            (ciAnd (ciFullSettle (o+5) 4 3 1 0) (ciFlag β)))))
    exact wiEx (wiEx (wiEx (wiEx (wiEx (wiBasic v)))))
  simp only [ite_eq_right h]
  exact wiBasic (ciTruth (¬β))

def certifiedRead (V : ZFCModel.{0}) (o a b c : V.obj) (r : GraphReader V)
    (J F π z x y : V.obj) (mode β : Prop) :=
  ∃ t u w v, V.mem t (V.power o) ∧ tapeBits V o J r.observer F r.grid r.listing t ∧
    readerBoard V o a b (V.power o) r t u w v ∧
    Pass V o (V.power o) r.tags V.empty V.empty x y v ∧
    checkedSign V o a b c π z x w mode β

def certAt (V : ZFCModel.{0}) (s : Nat → V.obj) (mode β : Prop) :=
  certifiedRead V (s 1) (s 2) (s 3) (s 4) (readerOf V s 10)
    (s 5) (s 0) (s 6) (s 7) (s 8) (s 9) mode β

theorem cert_formula (mode β : Prop) :
    witnessed (fun V s => certAt V s mode β) :=
  wiEx (wiEx (wiEx (wiEx
    (wiAnd (wiBasic (ciRealOf 3 5))
      (wiAnd (wiBasic (ciTapeBits 5 9 27 4 14 26 3))
        (wiAnd (wiBasic (ciReaderBoard 5 6 7 14 3 2 1 0))
          (wiAnd (wiBasic (ciBoundPass 5 28 12 13 0))
            (wiCheckedSign 5 6 7 8 10 11 12 1 mode β))))))))

end IU13B2.Dyadic.InternalTree.Loom
