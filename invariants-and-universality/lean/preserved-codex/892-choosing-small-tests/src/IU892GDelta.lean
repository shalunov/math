import IU892Inverse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
universe u
variable {X : Type u} [L.Structure X] {w c d f a b v x y : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w)

def GD (a c w : X) := ∃ F, Graph F w ∧ (∀ i t, Get F i t → OpenIn t c w) ∧ MeetIn a c F w

include Z hw hc in
theorem GD.borel (h : GD a c w) : BorelSet a c w := by
  obtain ⟨_,hf,ho,r⟩ := h
  exact meet_borel Z hf (fun _ _ t => open_borel Z hw hc (ho _ _ t)) r

include Z hw hc in
theorem closed_GD (h : Closed a c w) : GD a c w := by
  obtain ⟨sub,u,hu,op⟩ := h
  obtain ⟨f,hf,_,un,g⟩ := open_exhaustion Z hw hc op
  have cl (i t : X) (e : Get f i t) : Closed t c w :=
    ⟨(g _ _ e).2.1.1,(g _ _ e).2.2.2⟩
  have r := reverse_diff sub hu
  have v : DiffSet a a u := fun x =>
    ⟨fun hx => ⟨hx,fun t => ((hu x).mp t).2 hx⟩,And.left⟩
  exact open_gap Z hw hf hf un un cl cl r v

include Z hw hc in
theorem open_cap (ha : OpenIn a c w) (hb : OpenIn b c w) (h : Cap v a b) :
    OpenIn v c w := by
  obtain ⟨p,hp⟩ := Z.diff c a
  obtain ⟨q,hq⟩ := Z.diff c b
  obtain ⟨r,hr⟩ := Z.join p q
  have cl := Closed.join Z hw hc
    ⟨fun x e => ((hp x).mp e).1,a,reverse_diff ha.1 hp,ha⟩
    ⟨fun x e => ((hq x).mp e).1,b,reverse_diff hb.1 hq,hb⟩ hr
  obtain ⟨_,s,hs,ho⟩ := cl
  suffices s = v from this ▸ ho
  apply Z.ext
  intro x
  rw [hs x,hr x,hp x,hq x,h x]
  constructor
  · rintro ⟨u,t⟩
    exact ⟨Classical.byContradiction fun g => t (.inl ⟨u,g⟩),
      Classical.byContradiction fun g => t (.inr ⟨u,g⟩)⟩
  · exact fun k => ⟨ha.1 _ k.1,fun e => e.elim (fun p => p.2 k.1) (fun p => p.2 k.2)⟩

include Z hw hc in
theorem GD.cap (ha : GD a c w) (hb : GD b c w) (h : Cap v a b) :
    GD v c w := by
  obtain ⟨f,hf,of',u⟩ := ha
  obtain ⟨g,hg,og,t⟩ := hb
  obtain ⟨p,hp⟩ := Z.power c
  obtain ⟨l,hl,r⟩ := Z.makeMap w p (fun e => ∃ x y,
      Get (e (par f)) (e fstV) x ∧ Get (e (par g)) (e fstV) y ∧ Cap (e sndV) x y)
    (by apply D.ex; apply D.ex; apply D.conj; apply D.Get; apply D.conj; apply D.Get; apply capD)
    (by
      intro i hi
      obtain ⟨x,hx⟩ := hf.2.1 _ hi
      obtain ⟨y,hy⟩ := hg.2.1 _ hi
      obtain ⟨z,hz⟩ := cap_exists Z x y
      refine ⟨z,⟨(hp _).mpr (open_cap Z hw hc (of' _ _ hx) (og _ _ hy) hz).1,x,y,hx,hy,hz⟩,?_⟩
      rintro z' ⟨_,x',y',s,e,k⟩
      obtain rfl := hf.2.2 _ _ _ s hx
      obtain rfl := hg.2.2 _ _ _ e hy
      exact Z.ext fun r => (k r).trans (hz r).symm)
  change ∀ i z, Get l i z → ∃ x y, Get f i x ∧ Get g i y ∧ Cap z x y at r
  refine ⟨l,hl.1,?_,fun m => ?_⟩
  · intro i z e
    obtain ⟨_,_,k,j,o⟩ := r _ _ e
    exact open_cap Z hw hc (of' _ _ k) (og _ _ j) o
  rw [h m,u m,t m]
  constructor
  · rintro ⟨⟨s,d⟩,_,e⟩
    refine ⟨s,fun i z hi k => ?_⟩
    obtain ⟨x,y,v',w',s'⟩ := r _ _ k
    exact (s' m).mpr ⟨d _ _ hi v',e _ _ hi w'⟩
  · rintro ⟨s,d⟩
    refine ⟨⟨s,fun i x hi k => ?_⟩,s,fun i y hi j => ?_⟩
    · obtain ⟨z,e⟩ := hl.total hi
      obtain ⟨_,_,k',_,o⟩ := r _ _ e
      exact hf.2.2 _ _ _ k' k ▸ ((o m).mp (d _ _ hi e)).1
    · obtain ⟨z,e⟩ := hl.total hi
      obtain ⟨_,_,_,j',o⟩ := r _ _ e
      exact hg.2.2 _ _ _ j' j ▸ ((o m).mp (d _ _ hi e)).2

def RelOpen (a d c w : X) := ∃ u, OpenIn u c w ∧ Cap a d u
def ContinuousOn (f d c w : X) :=
  ∀ a b, OpenIn a c w → Pre f a b → RelOpen b d c w

include Z hw hc in
theorem rel_meet (ad : AD w) (hd : GD d c w) (hf : Graph f w)
    (r : ∀ i t, Get f i t → RelOpen t d c w) (e : MeetIn a d f w) : GD a c w := by
  obtain ⟨W,_,_,hW,gW,_⟩ := Pairing.enumerations Z hw
  obtain ⟨p,hp⟩ := Z.power c
  obtain ⟨q,hq⟩ := Z.product w p
  obtain ⟨R,_,hR⟩ := Z.relation hq (fun v =>
    ∃ t, Get (v (par f)) (v fstV) t ∧ Cap t (v (par d)) (v sndV))
    (by apply D.ex; apply D.conj; apply D.Get; apply capD)
  change ∀ i u, Get R i u ↔ i ∈ₘ w ∧ u ∈ₘ p ∧ ∃ t, Get f i t ∧ Cap t d u at hR
  obtain ⟨g,hg,h⟩ := choose_open Z hw ad hc ⟨hW,gW⟩ (R:=R) (by
    intro i hi
    obtain ⟨t,k⟩ := hf.2.1 _ hi
    obtain ⟨u,ho,s⟩ := r i t k
    exact ⟨u,ho,(hR _ _).mpr ⟨hi,(hp _).mpr ho.1,t,k,s⟩⟩)
  obtain ⟨b,hb⟩ := Z.meet c g w
  have gδ : GD b c w := ⟨g,hg,fun _ _ k => (h _ _ k).1,hb⟩
  refine GD.cap Z hw hc hd gδ (fun x => ?_)
  rw [e x,hb x]
  constructor
  · rintro ⟨xd,v⟩
    refine ⟨xd,(hd.borel Z hw hc).1 _ xd,fun i u hi k => ?_⟩
    obtain ⟨_,_,_,t,q'⟩ := (hR _ _).mp (h _ _ k).2
    exact ((q' x).mp (v _ _ hi t)).2
  · rintro ⟨xd,_,v⟩
    refine ⟨xd,fun i t hi k => ?_⟩
    obtain ⟨u,j⟩ := hg.2.1 _ hi
    obtain ⟨_,_,_,t',q'⟩ := (hR _ _).mp (h _ _ j).2
    exact hf.2.2 _ _ _ t' k ▸ (q' x).mpr ⟨xd,v _ _ hi j⟩

#print axioms rel_meet
#print axioms closed_GD
end IU892Transfer
