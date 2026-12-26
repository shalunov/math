import IU892Printed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

open IU823FO (leP leQ ll ltS Sle nlt split_lt total refl next trans tll llt)
variable {o r p q l E D₀ ν κ : X}

def ProductN (b x y : X) := ∃ d, ProductOf d x y ∧ CardAs b d

theorem productND {α : Type*} (b x y : α) :
    D fun e : α → X => ProductN (e b) (e x) (e y) := by
  unfold ProductN; apply D.ex; apply D.conj; apply D.ProductOf; apply D.CardAs

theorem productN_read (b x y : N B) : ProductN b.v x.v y.v ↔ b = times x y := by
  constructor
  · rintro ⟨d,g,h⟩
    exact cards_eq Z hw h (cards_times Z hw x y (card_identity Z _) (card_identity Z _) g)
  rintro rfl
  obtain ⟨d,g⟩ := Z.product x.v y.v
  exact ⟨d,g,cards_times Z hw x y (card_identity Z _) (card_identity Z _) g⟩

/-- A lower rational cut for the ratio mu(a)/mu(k), using any rational
upper bound p/q on the denominator which still gives strict inequality. -/
def RatioAt (mu k a i j w : X) :=
  RatCode i j w ∧ ∃ p q u v, RatCode p q w ∧ Positive p ∧ ¬ PositiveAt mu k p q ∧
    ProductN u i p ∧ ProductN v j q ∧ PositiveAt mu a u v

theorem ratioD {α : Type*} (mu k a i j w : α) :
    D fun e : α → X => RatioAt (e mu) (e k) (e a) (e i) (e j) (e w) := by
  unfold RatioAt; apply D.conj; apply D.RatCode
  apply D.ex; apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.RatCode
  apply D.conj; apply D.Positive; apply D.conj; apply D.neg; apply D.PositiveAt
  apply D.conj; apply productND; apply D.conj; apply productND; apply D.PositiveAt

def AboveMass (mu k : X) (p q : N B) :=
  0 < p ∧ 0 < q ∧ ¬ PositiveAt mu k p.v q.v

include hm in
theorem ratio_read (i j : N B) :
    RatioAt mu k a i.v j.v w ↔ 0 < j ∧ ∃ p q : N B,
      AboveMass Z hw mu k p q ∧ PositiveAt mu a (times i p).v (times j q).v := by
  constructor
  · rintro ⟨⟨_,_,hj⟩,p,q,u,v,⟨pw,qw,hq⟩,hp,up,t,s,l⟩
    obtain ⟨uw,vw,_⟩ := l.ratCode hm
    let P : N B := ⟨p,pw⟩
    let Q : N B := ⟨q,qw⟩
    have h₁ : u = (times i P).v := congrArg N.v ((productN_read Z hw ⟨u,uw⟩ i P).mp t)
    have h₂ : v = (times j Q).v := congrArg N.v ((productN_read Z hw ⟨v,vw⟩ j Q).mp s)
    exact ⟨as_pos Z hw hj,P,Q,⟨as_pos Z hw hp,as_pos Z hw hq,up⟩,h₁ ▸ h₂ ▸ l⟩
  rintro ⟨hj,p,q,⟨hp,hq,up⟩,l⟩
  exact ⟨rat Z hw _ _ hj,_,_,_,_,rat Z hw _ _ hq,⟨_,hp⟩,up,
    (productN_read Z hw _ i p).mpr rfl,(productN_read Z hw _ j q).mpr rfl,l⟩

section
open IU823FO
theorem mul_exchange {M : Model.{u}} (a b c d : N M) :
    times (times a b) (times c d) = times (times a c) (times b d) := by
  rw [← times_assoc,times_rotate a b c,times_assoc]
end

include hm in
theorem ratio_down (i j m n : N B) (j0 : 0 < j)
    (le : times i n ≤ times m j) (h : RatioAt mu k a m.v n.v w) :
    RatioAt mu k a i.v j.v w := by
  obtain ⟨_,p,q,b,r⟩ := (ratio_read Z hw hm m n).mp h
  refine (ratio_read Z hw hm i j).mpr ⟨j0,p,q,b,pos_le Z hw hm (time_pos j0 b.2.1) ?_ r⟩
  rw [mul_exchange i p n q,mul_exchange m p j q]
  exact times_le _ le

#print axioms ratio_read
#print axioms ratio_down
end IU892Transfer
