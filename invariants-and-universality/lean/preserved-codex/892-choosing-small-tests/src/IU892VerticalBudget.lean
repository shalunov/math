import IU892TailBudget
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

include Z hw hc hm in
theorem vertical_budget (m : N B) (hf : Graph F w)
    (cost : ∀ i : N B, ∀ E, Get F i.v E → BorelRelation E c w ∧
      ∀ r v, r ∈ₘ c → Section v E r c → Budget mu v (pow (S i)).v)
    (t : TailOf a F m.v w) :
    BorelRelation a c w ∧ ∀ r b, r ∈ₘ c → Section b a r c → Budget mu b m.v := by
  refine ⟨tail_relation Z hf (fun i E e => (cost ⟨i,hf.domain e⟩ _ e).1) t,?_⟩
  intro r b rc h
  obtain ⟨G,hG,u⟩ := Z.sections hf r c
  have bill (i : N B) (v : X) (e : Get G i.v v) :
      BorelSet v c w ∧ Budget mu v (pow (S i)).v := by
    obtain ⟨E,g⟩ := hf.2.1 _ i.ok
    have q := u _ _ _ g e
    exact ⟨section_borel Z (cost i E g).1 rc q,(cost i E g).2 _ _ rc q⟩
  refine (tail_budget Z hw hc hm m (a:=b) hG bill ?_).2
  intro x
  rw [h x]
  constructor
  · rintro ⟨xc,p,op,pa⟩
    obtain ⟨i,E,iw,im,f,q⟩ := (t p).mp pa
    obtain ⟨v,e⟩ := hG.2.1 _ iw
    exact ⟨i,v,iw,im,e,(u _ _ _ f e x).mpr ⟨xc,p,op,q⟩⟩
  rintro ⟨i,v,iw,im,e,q⟩
  obtain ⟨E,f⟩ := hf.2.1 _ iw
  obtain ⟨xc,p,op,pe⟩ := (u _ _ _ f e x).mp q
  exact ⟨xc,p,op,(t _).mpr ⟨i,E,iw,im,f,pe⟩⟩

#print axioms vertical_budget
end IU892Transfer
