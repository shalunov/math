import IU892NullEnvelope
import IU892DCategory
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure IU.SmallTests.Paste
universe u
variable {X : Type u} [L.Structure X] {w mu c F G J n i d a b : X}
variable (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w) (hm : Probability mu c w)

include Z hw ad hc hm in
theorem explicit_open_covers (hF : Graph F w) (sm : ∀ i a, Get F i a → OuterNull mu a c w)
    (hJ : ListsPairs J w) :
    ∃ G, Graph G w ∧ ∀ n i d a b, PairAt J n i d → Get F i a → Get G n b →
      OpenIn b c w ∧ Sub a b ∧ Budget mu b d := by
  obtain ⟨W,_,_,gw,words,_⟩ := Pairing.enumerations Z hw
  obtain ⟨p,hp⟩ := Z.power c
  obtain ⟨v,hv⟩ := Z.product w p
  obtain ⟨R,_,hr⟩ := Z.relation hv (fun e => ∃ i d a, PairAt (e (par J)) (e fstV) i d ∧
    Get (e (par F)) i a ∧ Sub a (e sndV) ∧ Budget (e (par mu)) (e sndV) d)
    (by apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply dPairAt
        apply D.conj; apply D.Get; apply D.conj; apply D.sub; apply D.Budget)
  change ∀ n b, Get R n b ↔ n ∈ₘ w ∧ b ∈ₘ p ∧
    ∃ i d a, PairAt J n i d ∧ Get F i a ∧ Sub a b ∧ Budget mu b d at hr
  obtain ⟨G,hG,o⟩ := choose_open Z hw ad hc ⟨gw,words⟩ (R:=R) (by
    intro n nw
    obtain ⟨i,d,iw,dw,h⟩ := hJ.read nw
    obtain ⟨a,t⟩ := hF.2.1 i iw
    obtain ⟨b,op,sub,q⟩ := null_open_budget Z hw ad hc hm (sm _ _ t) dw
    exact ⟨b,op,(hr n b).mpr ⟨nw,(hp _).mpr op.1,i,d,a,h,t,sub,q⟩⟩)
  refine ⟨G,hG,fun n i d a b j g e => ?_⟩
  obtain ⟨op,k⟩ := o _ _ e
  obtain ⟨_,_,i',d',a',p',g',r⟩ := (hr _ _).mp k
  obtain ⟨rfl,rfl⟩ := j.unique p' hJ
  obtain rfl := hF.2.2 _ _ _ g' g
  exact ⟨op,r⟩

def CoverRow (J G c i t : X) := ∀ x, x ∈ₘ t ↔ x ∈ₘ c ∧
  ∀ n d b, PairAt J n i d → Get G n b → x ∈ₘ b

theorem coverRowD {α : Type*} (J G c i t : α) :
    D fun v : α → X => CoverRow (v J) (v G) (v c) (v i) (v t) := by
  unfold CoverRow
  apply D.all; apply D.iff; apply D.atom; apply D.conj; apply D.atom
  apply D.all; apply D.all; apply D.all; apply D.imp; apply dPairAt
  apply D.imp; apply D.Get; apply D.atom

theorem cover_bank (Z : ZF X) (J G c w : X) :
    ∃ R, Graph R w ∧ ∀ i t, Get R i t → CoverRow J G c i t := by
  refine Grouped.build Z w (fun v => CoverRow (v (par J)) (v (par G)) (v (par c))
    (v fstV) (v sndV)) (by apply coverRowD) ?_
  intro i _
  obtain ⟨t,r⟩ := Z.cut c (fun v => ∀ n d b, PairAt (v (param J)) n (v (param i)) d →
    Get (v (param G)) n b → v arg ∈ₘ b)
    (by apply D.all; apply D.all; apply D.all; apply D.imp; apply dPairAt
        apply D.imp; apply D.Get; apply D.atom)
  exact ⟨t,r,fun _ p => Z.ext fun x => (p x).trans (r x).symm⟩

include Z hw hc hm in
theorem cover_null (hJ : ListsPairs J w) (inj : InjectiveOn J) (iw : i ∈ₘ w)
    (hG : Graph G w) (bank : ∀ n d u, PairAt J n i d → Get G n u →
      OpenIn u c w ∧ Budget mu u d) (r : CoverRow J G c i b) :
    NullBorel mu b c w := by
  obtain ⟨H,hH,s⟩ := Grouped.build Z w (fun v => ∃ n,
    PairAt (v (par J)) n (v (par i)) (v fstV) ∧ Get (v (par G)) n (v sndV))
    (by apply D.ex; apply D.conj; apply dPairAt; apply D.Get)
    (by intro d dw
        obtain ⟨n,p⟩ := hJ.hit Z iw dw
        obtain ⟨_,e,_⟩ := id p
        obtain ⟨t,g⟩ := hG.2.1 n (hJ.1.domain e)
        refine ⟨t,⟨n,p,g⟩,?_⟩
        rintro v ⟨n',p',g'⟩
        obtain rfl := Grouped.index_unique Z inj p' p
        exact hG.2.2 _ _ _ g' g)
  change ∀ d t, Get H d t → ∃ n, PairAt J n i d ∧ Get G n t at s
  have meet : MeetIn b c H w := by
    intro x
    rw [r x]
    apply and_congr_right
    intro _
    constructor
    · intro h d u _ e
      obtain ⟨n,p,g⟩ := s _ _ e
      exact h n d u p g
    intro h n d u t g
    obtain ⟨l,m,_,mw,k⟩ := hJ.read (hG.domain g)
    obtain ⟨rfl,rfl⟩ := t.unique k hJ
    obtain ⟨y,e⟩ := hH.2.1 _ mw
    obtain ⟨j,p,g'⟩ := s _ _ e
    obtain rfl := Grouped.index_unique Z inj p t
    exact hG.2.2 _ _ _ g' g ▸ h _ _ mw e
  have bor : BorelSet b c w := by
    refine meet_borel Z hH (fun d t e => ?_) meet
    obtain ⟨n,p,g⟩ := s _ _ e
    exact open_borel Z hw hc (bank _ _ _ p g).1
  refine null_of_budgets Z hw hm bor (fun d dw _ o ho pos => ?_)
  obtain ⟨u,e⟩ := hH.2.1 _ dw
  obtain ⟨n,p,g⟩ := s _ _ e
  obtain ⟨op,bd⟩ := bank _ _ _ p g
  exact bd o ho (hm.mono Z hw bor (open_borel Z hw hc op)
    (fun x h => ((meet x).mp h).2 _ _ dw e) pos)

#print axioms cover_null
end IU892Transfer
