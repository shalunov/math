import IU892CheapLists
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

theorem cheap_bank (Z : ZF X) (mu n c d H : X) (hR : BankAt R w) :
    ∃! V, CheapBank R V mu n c w d H := by
  have ex (i f : X) (l : Get R i f) : ∃! g, CheapLevel f g mu n c w d H := by
    apply cheap_level Z mu n c d H (hR.2.1 i f l)
    intro k s u
    obtain ⟨m,_,_,p⟩ := hR.2.2 i k s ⟨f,l,u⟩
    exact ⟨m,p⟩
  obtain ⟨V,hV,r⟩ := Grouped.build Z w (fun v => ∀ f, Get (v (par R)) (v fstV) f →
    CheapLevel f (v sndV) (v (par mu)) (v (par n)) (v (par c)) (v (par w)) (v (par d)) (v (par H)))
    (by apply D.all; apply D.imp; apply D.Get; apply cheapLevelD)
    (by intro i iw
        obtain ⟨f,l⟩ := hR.1.2.1 _ iw
        obtain ⟨g,p,u⟩ := ex i f l
        exact ⟨g,fun _ r => hR.1.2.2 _ _ _ l r ▸ p,fun _ q => u _ (q _ l)⟩)
  change ∀ i g, Get V i g → ∀ f, Get R i f → CheapLevel f g mu n c w d H at r
  refine ⟨V,⟨hV,fun _ _ _ l e => r _ _ e _ l⟩,?_⟩
  rintro Y ⟨hY,t⟩
  refine Z.mapExt hY hV ?_
  intro i iw f g u v
  obtain ⟨a,l⟩ := hR.1.2.1 _ iw
  exact (ex _ _ l).unique (t _ _ _ l u) (r _ _ v _ l)

theorem cheap_read (hR : BankAt R w) (p : CheapBank R V mu n c w d H) (l : ListAt V j k t) :
    ∃ s, ListAt R j k s ∧ CheapList s t mu n c w d H := by
  obtain ⟨g,gj,tg⟩ := l
  obtain ⟨f,l⟩ := hR.1.2.1 _ (p.1.domain gj)
  have h := p.2 j f g l gj
  obtain ⟨s,e⟩ := (hR.2.1 _ _ l).2.1 _ (h.1.domain tg)
  exact ⟨s,⟨f,l,e⟩,h.2 _ _ _ e tg⟩

theorem cheap_valid (Z : ZF X) (hR : BankAt R w) (p : CheapBank R V mu n c w d H) :
    BankAt V w := by
  refine ⟨p.1,?_,?_⟩
  · intro j g gj
    obtain ⟨f,l⟩ := hR.1.2.1 _ (p.1.domain gj)
    exact (p.2 j f g l gj).1
  intro j k t l
  obtain ⟨s,r,m,gs,gt,_⟩ := cheap_read hR p l
  obtain ⟨a,aw,ap,h⟩ := hR.2.2 j k s r
  obtain rfl := h.dom_eq Z gs
  exact ⟨_,aw,ap,gt⟩

theorem cheap_pick (hR : BankAt R w) (p : CheapBank R V mu n c w d H) (l : Picks V f g w) :
    Picks R f g w := by
  refine ⟨l.1,l.2.1,?_⟩
  intro j k i e t
  obtain ⟨u,_,r,o⟩ := l.2.2 j k i e t
  obtain ⟨s,v,_,gs,gt,_⟩ := cheap_read hR p r
  obtain ⟨a,h⟩ := gs.2.1 _ (gt.domain o)
  exact ⟨s,a,v,h⟩

theorem bank_value (hR : BankAt R w) (a : ListAt R j k s) (b : ListAt R j k t) : s = t := by
  obtain ⟨f,p,u⟩ := a
  obtain ⟨g,q,v⟩ := b
  obtain rfl := hR.1.2.2 _ _ _ p q
  exact (hR.2.1 _ _ p).2.2 _ _ _ u v

theorem bank_slot (hR : BankAt R w) (jw : j ∈ₘ w) (kw : k ∈ₘ w) :
    ∃ t, ListAt R j k t := by
  obtain ⟨f,p⟩ := hR.1.2.1 _ jw
  obtain ⟨s,u⟩ := (hR.2.1 _ _ p).2.1 _ kw
  exact ⟨s,f,p,u⟩

#print axioms cheap_valid
end IU892Transfer
