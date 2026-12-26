import IU892NormalizedIsomorphism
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

variable {ρ : X}

include Z hw hm in
theorem original_certificates (bk : BorelSet k c w) (norm : Normalized ν mu k c w)
    (ak : Sub a k) (iso : ModNull ν ρ a b h g c w) (bt : BorelSet t c w) :
    (∃ p, Pre h t p ∧ BorelSet p c w ∧ (NullBorel ρ t c w ↔ NullBorel mu p c w)) ∧
    (∃ q v, Pre g t q ∧ Cap v t k ∧ BorelSet q c w ∧ BorelSet v c w ∧
      (NullBorel mu v c w ↔ NullBorel ρ q c w)) := by
  obtain ⟨⟨p,pr,bp,u⟩,⟨q,r,bq,y⟩⟩ := iso.transport Z bt
  have pk := BM.sub_trans (pr.sub iso.inv.forward.1) ak
  have pp : Cap p p k := fun x => ⟨fun e => ⟨e,pk x e⟩,And.left⟩
  obtain ⟨v,l⟩ := cap_exists Z t k
  exact ⟨⟨p,pr,bp,u.trans (normalized_null Z hw hm norm bk bp pp)⟩,
    ⟨q,v,r,l,bq,l.borel Z bt bk,(normalized_null Z hw hm norm bk bt l).symm.trans y⟩⟩

/- The untrimmed continuous extension gives the original G-delta
input to the compact-piece argument. Its bounds here come from the
exact normalized fair pushforward of the same distribution. -/
include Z hw hc hm ad in
theorem normalized_monochromatic (ck : Closed k c w) (nk : ¬ NullBorel mu k c w)
    (atom : NoPointMass mu k c w) (A : X) :
    ∃ t, Closed t c w ∧ Sub t k ∧ (Sub t A ∨ DisjointIn t A) ∧ ¬ NullBorel mu t c w := by
  obtain ⟨ν,ρ,d,f,_,_,_,_,norm,fair,H,ct,push,_⟩ :=
    normalized_isomorphism Z hw hc hm ad ck nk atom
  have coin : CoinPart Z hw ν k c :=
    ⟨d,f,H.gd,H.domain,H.positive,H.graph,H.inj,ct,fair_push_bound Z hw fair push hc⟩
  obtain ⟨t,cl,tk,side,n⟩ := closed_piece Z hw hc ad norm.1 coin A
  exact ⟨t,cl,tk,side,fun t0 => n ((normalized_null Z hw hm norm (closed_borel Z hw hc ck)
    t0.1 (b:=t) (fun x => ⟨fun v => ⟨v,tk x v⟩,And.left⟩)).mpr t0)⟩

include Z hw hc hm ad in
theorem completed_via_isomorphism (ha : Sub a c) : Completed mu a c w := by
  by_contra bad
  obtain ⟨k,ck,nk,atom,_,mono⟩ := failure_diffuse Z hw ad hc hm ha bad
  obtain ⟨t,cl,tk,side,n⟩ := normalized_monochromatic Z hw hc hm ad ck nk atom a
  exact n (mono _ cl tk side)

#print axioms original_certificates
#print axioms normalized_monochromatic
#print axioms completed_via_isomorphism
end IU892Transfer
