import IU892LexOrder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c d mu f a b e v k x y z s : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)

include Z hw hc hm in
theorem empty_closed_null (h : EmptySet z) : Closed z c w ∧ NullBorel mu z c w := by
  have cl : Closed z c w := ⟨fun t m => (h t m).elim,c,
    fun t => ⟨fun l => ⟨l,h t⟩,And.left⟩,full_open hw hc⟩
  have bo := closed_borel Z hw hc cl
  obtain ⟨S,H,F,_,g,_⟩ := hm
  obtain ⟨r,hr⟩ := F.2.1 _ ((H _).mpr bo)
  exact ⟨cl,bo,r,hr,g _ _ h hr⟩

include Z hw hc in
theorem closed_cylinder (hk : Closed k c w) (hs : Word s w) (h : Cylinder a s k) :
    Closed a c w := by
  obtain ⟨t,r⟩ := Z.cylinder c s
  obtain ⟨b,hb,g⟩ := id hc
  obtain ⟨b',n,hb',hn,p⟩ := hs
  obtain rfl := BaireCat.same_binary Z hb hb'
  have tl : Level t c b n := by
    refine ⟨fun _ e => ((r _).mp e).1,fun u hu x y xt yc ux uy => (r y).mpr ⟨yc,?_⟩⟩
    obtain ⟨xc,sx⟩ := (r x).mp xt
    exact BM.sub_trans (prefixes_sub Z p.1 hu.1 ((g x).mp xc).1.2.2 sx ux (BM.sub_refl _)) uy
  have ct : Closed t c w := ⟨tl.1,(tl.clopen Z hw hb g hn).2⟩
  refine Cap.closed Z ?_ hk ct
  exact fun y => (h y).trans (and_congr_right fun l => ((r y).trans (and_iff_right (hk.1 _ l))).symm)

/- Internal selection constructs a single conull G-delta, with one
closed null omission per word. The omissions may depend on the word. -/
include Z hw hc hm in
theorem omit_words (ad : AD w) (hk : GD k c w) {P : X → X → X → X → X → X → Prop}
    (dp : ∀ {α : Type u} (k mu c w s a : α), D fun v : α → X => P (v k) (v mu) (v c) (v w) (v s) (v a))
    (sel : ∀ s, Word s w → ∃ a, Closed a c w ∧ NullBorel mu a c w ∧ P k mu c w s a) :
    ∃ d e, GD d c w ∧ DiffSet d k e ∧ NullBorel mu e c w ∧
      ∀ s, Word s w → ∃ a, Sub a e ∧ P k mu c w s a := by
  obtain ⟨W,_,_,fw,enum,_⟩ := Pairing.enumerations Z hw
  obtain ⟨p,hp⟩ := Z.power c
  obtain ⟨r,hr⟩ := Z.product w p
  obtain ⟨R,_,hR⟩ := Z.relation hr (fun v =>
    NullBorel (v (par mu)) (v sndV) (v (par c)) (v (par w)) ∧
      ∃ s, Get (v (par W)) (v fstV) s ∧ P (v (par k)) (v (par mu)) (v (par c)) (v (par w)) s (v sndV))
    (by apply D.conj; apply D.NullBorel; apply D.ex; apply D.conj; apply D.Get; apply dp)
  change ∀ i a, Get R i a ↔ i ∈ₘ w ∧ a ∈ₘ p ∧ NullBorel mu a c w ∧
    ∃ s, Get W i s ∧ P k mu c w s a at hR
  obtain ⟨F,hF,t⟩ := choose_closed Z hw ad hc ⟨fw,enum⟩ (R:=R) (by
    intro i hi
    obtain ⟨s,gs⟩ := fw.2.1 i hi
    obtain ⟨a,cl,n,q⟩ := sel s ((enum s).mp ⟨i,gs⟩)
    exact ⟨a,cl,(hR i a).mpr ⟨hi,(hp _).mpr cl.1,n,s,gs,q⟩⟩)
  obtain ⟨e,he⟩ := Z.collect hF
  have cl := fun i a (g : Get F i a) => (t i a g).1
  have ne := null_sequence Z hw hm hF (fun i a g => ((hR i a).mp (t i a g).2).2.2.1) he
  obtain ⟨o,ho⟩ := Z.diff c e
  have go : GD o c w := open_gap Z hw hF hF he he cl cl ho
    (fun x => ⟨fun q => ⟨q,((ho _).mp q).2⟩,And.left⟩)
  obtain ⟨d,hd⟩ := Z.diff k e
  have cap : Cap d k o := fun x => (hd x).trans
    (and_congr_right fun h => ((ho x).trans (and_iff_right ((hk.borel Z hw hc).1 x h))).symm)
  refine ⟨d,e,GD.cap Z hw hc hk go cap,hd,ne,fun s hs => ?_⟩
  obtain ⟨i,gs⟩ := (enum s).mpr hs
  obtain ⟨a,g⟩ := hF.2.1 i (fw.domain gs)
  obtain ⟨_,_,_,s',gs',pa⟩ := (hR i a).mp (t i a g).2
  obtain rfl := fw.2.2 _ _ _ gs' gs
  exact ⟨a,fun x h => (he x).mpr ⟨i,a,fw.domain gs,g,h⟩,pa⟩

#print axioms omit_words
end IU892Transfer
