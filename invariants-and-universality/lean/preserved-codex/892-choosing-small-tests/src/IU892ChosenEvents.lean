import IU892RepeatedWords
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

include Z in
theorem chosen_events (hA : BankAt A w) (p : Picks A g h w) :
    ∃ F, Graph F w ∧ (∀ j E, Get F j E →
      ∃ k i l, Get g j k ∧ Get h j i ∧ ListAt A j k l ∧ Get l i E) ∧
      ∀ j k i l E, Get g j k → Get h j i → ListAt A j k l → Get l i E → Get F j E := by
  obtain ⟨F,u,r⟩ := build Z w (fun v => ∃ k i l,
    Get (v (par g)) (v fstV) k ∧ Get (v (par h)) (v fstV) i ∧
    ListAt (v (par A)) (v fstV) k l ∧ Get l i (v sndV))
    (by apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.conj
        apply D.Get; apply D.conj; apply D.ListAt; apply D.Get)
    (by intro j jw
        obtain ⟨k,q⟩ := p.1.total jw
        obtain ⟨i,b⟩ := p.2.1.total jw
        obtain ⟨l,E,t,y⟩ := p.2.2 _ _ _ q b
        refine ⟨E,⟨k,i,l,q,b,t,y⟩,?_⟩
        rintro E' ⟨k',i',l',q',b',t',y'⟩
        obtain rfl := p.1.single q' q
        obtain rfl := p.2.1.single b' b
        obtain rfl := bank_value hA t' t
        obtain ⟨_,_,_,v⟩ := hA.2.2 _ _ _ t
        exact v.2.2 _ _ _ y' y)
  change ∀ j E, Get F j E → ∃ k i l, Get g j k ∧ Get h j i ∧ ListAt A j k l ∧ Get l i E at r
  refine ⟨F,u,r,?_⟩
  intro j k i l E q b t y
  obtain ⟨E',a⟩ := u.2.1 _ (p.1.1.domain q)
  obtain ⟨k',i',l',q',b',t',y'⟩ := r _ _ a
  obtain rfl := p.1.single q' q
  obtain rfl := p.2.1.single b' b
  obtain rfl := bank_value hA t' t
  obtain ⟨_,_,_,v⟩ := hA.2.2 _ _ _ t
  exact v.2.2 _ _ _ y' y ▸ a

def Survives (F z t x c w : X) : Prop :=
  ∀ m, m ∈ₘ w → ∀ s, Word s w → ∃ j E U,
    ¬ j ∈ₘ m ∧ Get F j E ∧ Cylinder U s c ∧ NonmeagerTest z t z E x U c w

#print axioms chosen_events
end IU892Transfer
