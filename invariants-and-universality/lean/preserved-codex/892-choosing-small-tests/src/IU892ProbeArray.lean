import IU892InnerRegular
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure IU.SmallTests.Paste
universe u
variable {X : Type u} [L.Structure X] {w mu c F J G a i t : X}
variable (Z : ZF X) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w) (hm : Probability mu c w)

include Z hw ad hc in
theorem simultaneous_probes (hF : Graph F w) (hJ : ListsPairs J w) (mu : X) :
    ∃ G, Graph G w ∧ ∀ n i d a b, PairAt J n i d → Get F i a → Get G n b →
      Closed b c w ∧ InnerProbe J a mu c w d b := by
  obtain ⟨W,_,_,gw,words,_⟩ := Pairing.enumerations Z hw
  obtain ⟨p,hp⟩ := Z.power c
  obtain ⟨v,hv⟩ := Z.product w p
  obtain ⟨R,_,hr⟩ := Z.relation hv (fun e => ∃ i d a, PairAt (e (par J)) (e fstV) i d ∧
    Get (e (par F)) i a ∧ InnerProbe (e (par J)) a (e (par mu)) (e (par c)) (e (par w)) d (e sndV))
    (by apply D.ex; apply D.ex; apply D.ex; apply D.conj; apply dPairAt
        apply D.conj; apply D.Get; apply innerProbeD)
  change ∀ n b, Get R n b ↔ n ∈ₘ w ∧ b ∈ₘ p ∧
    ∃ i d a, PairAt J n i d ∧ Get F i a ∧ InnerProbe J a mu c w d b at hr
  obtain ⟨G,hG,o⟩ := choose_closed Z hw ad hc ⟨gw,words⟩ (R:=R) (by
    intro n nw
    obtain ⟨i,d,iw,dw,h⟩ := hJ.read nw
    obtain ⟨a,t⟩ := hF.2.1 i iw
    obtain ⟨b,cl,q⟩ := inner_probe Z hw hc hJ dw a mu
    exact ⟨b,cl,(hr n b).mpr ⟨nw,(hp _).mpr cl.1,i,d,a,h,t,q⟩⟩)
  refine ⟨G,hG,fun n i d a b j g e => ?_⟩
  obtain ⟨cl,k⟩ := o _ _ e
  obtain ⟨_,_,i',d',a',p',g',r⟩ := (hr _ _).mp k
  obtain ⟨rfl,rfl⟩ := j.unique p' hJ
  obtain rfl := hF.2.2 _ _ _ g' g
  exact ⟨cl,r⟩

def FiberOf (J G i w f : X) := Graph f w ∧ ∀ d b, Get f d b →
  ∃ n, PairAt J n i d ∧ Get G n b

theorem fiberD {α : Type*} (J G i w f : α) :
    D fun e : α → X => FiberOf (e J) (e G) (e i) (e w) (e f) := by
  unfold FiberOf
  apply D.conj; apply D.Graph; apply D.all; apply D.all; apply D.imp; apply D.Get
  apply D.ex; apply D.conj; apply dPairAt; apply D.Get

theorem fiber_exists (Z : ZF X) (hJ : ListsPairs J w) (inj : InjectiveOn J)
    (hG : Graph G w) (iw : i ∈ₘ w) : ∃ f, FiberOf J G i w f := by
  obtain ⟨f,hf,p⟩ := Grouped.build Z w (fun v => ∃ n,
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
  exact ⟨f,hf,p⟩

theorem fiber_unions (Z : ZF X) (hJ : ListsPairs J w) (inj : InjectiveOn J)
    (hG : Graph G w) :
    ∃ R, Graph R w ∧ ∀ i l, Get R i l → ∃ f, FiberOf J G i w f ∧ SeqUnion l f w := by
  refine Grouped.build Z w (fun v => ∃ f, FiberOf (v (par J)) (v (par G)) (v fstV) (v (par w)) f ∧
    SeqUnion (v sndV) f (v (par w))) (by apply D.ex; apply D.conj; apply fiberD; apply D.SeqUnion) ?_
  intro i iw
  obtain ⟨f,hf⟩ := fiber_exists Z hJ inj hG iw
  obtain ⟨l,ul⟩ := Z.collect hf.1
  refine ⟨l,⟨f,hf,ul⟩,?_⟩
  rintro b ⟨g,hg,ub⟩
  change FiberOf J G i w g at hg
  have eq := Z.mapExt hg.1 hf.1 (by
    intro d _ x y e k
    obtain ⟨n,p,g⟩ := hg.2 _ _ e
    obtain ⟨m,q,h⟩ := hf.2 _ _ k
    obtain rfl := Grouped.index_unique Z inj p q
    exact hG.2.2 _ _ _ g h)
  subst g
  exact Z.ext fun x => (ub x).trans (ul x).symm

include Z hw ad hc hm in
theorem borel_inner_rows (hF : Graph F w) (sub : ∀ i a, Get F i a → Sub a c) :
    ∃ R, Graph R w ∧ ∀ i a l, Get F i a → Get R i l →
      BorelSet l c w ∧ Sub l a ∧ ∀ t, DiffSet t a l → OuterNull mu t c w := by
  obtain ⟨J,hJ,inj⟩ := Grouped.bijection Z hw
  obtain ⟨G,hG,p⟩ := simultaneous_probes Z hw ad hc hF hJ mu
  obtain ⟨R,hR,r⟩ := fiber_unions Z hJ inj hG
  refine ⟨R,hR,fun i a l e g => ?_⟩
  obtain ⟨f,hf,u⟩ := r i l g
  have claim (t : X) (dt : DiffSet t a l) :=
    probe_exhausts Z hw ad hc hm hJ (sub _ _ e) hf.1
      (fun d b h => by obtain ⟨n,j,m⟩ := hf.2 _ _ h; exact p n i d a b j e m) u dt
  obtain ⟨v,dv⟩ := Z.diff a l
  exact ⟨(claim v dv).1,(claim v dv).2.1,fun _ t => (claim _ t).2.2⟩

#print axioms borel_inner_rows
end IU892Transfer
