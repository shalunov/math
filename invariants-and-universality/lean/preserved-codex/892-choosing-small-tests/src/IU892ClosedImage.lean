import IU892ImageLimit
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

def ImageOf (b f a : X) := ∀ y, y ∈ₘ b ↔ ∃ x, x ∈ₘ a ∧ Get f x y

theorem imageOfD {α : Type*} (b f a : α) :
    D fun e : α → X => ImageOf (e b) (e f) (e a) := by
  unfold ImageOf; apply D.all; apply D.iff; apply D.atom; apply D.ex
  apply D.conj; apply D.atom; apply D.Get

include Z in
theorem image_exists (hf : MapTo f d c) (a : X) : ∃ b, ImageOf b f a := by
  obtain ⟨b,u⟩ := Z.cut c (fun v => ∃ x, x ∈ₘ v (param a) ∧ Get (v (param f)) x (v arg))
    (by apply D.ex; apply D.conj; apply D.atom; apply D.Get)
  exact ⟨b,fun y => (u y).trans ⟨And.right,fun ⟨x,l,e⟩ => ⟨hf.range e,x,l,e⟩⟩⟩

include Z hw hc in
theorem image_closed (hf : MapTo f d c) (h : ContinuousOn f d c w)
    (ca : Closed a c w) (sa : Sub a d) (im : ImageOf b f a) : Closed b c w := by
  obtain ⟨B',bb,pc⟩ := id hc
  obtain ⟨u,du⟩ := Z.diff c b
  refine ⟨fun z z' => ?_,u,du,fun _ xu => ((du _).mp xu).1,?_⟩
  · obtain ⟨_,_,e⟩ := (im _).mp z'
    exact hf.range e
  intro y yu
  obtain ⟨yc,yb⟩ := (du _).mp yu
  have hy := script Z hw hc yc
  by_contra bad
  have lev (i : X) (iw : i ∈ₘ w) : ∃ x z, x ∈ₘ a ∧ Get f x z ∧ AgreeBefore y z i := by
    obtain ⟨s,r,t⟩ := BM.restrict_script Z ((pc _).mp yc) (hw.closed Z iw)
    by_contra no
    refine bad ⟨s,⟨_,_,bb,iw,r⟩,t,fun z zc sz => (du _).mpr ⟨zc,?_⟩⟩
    intro zb
    obtain ⟨x,xa,e⟩ := (im _).mp zb
    exact no ⟨x,z,xa,e,BM.prefix_ag r.1 hy (script Z hw hc zc) t sz⟩
  obtain ⟨x,xa,g⟩ := limit_input Z hw hc ca lev
  obtain ⟨z,p⟩ := hf.total (sa _ xa)
  have zc := hf.range p
  have hz := script Z hw hc zc
  suffices eq : y = z from yb (eq.symm ▸ (im _).mpr ⟨_,xa,p⟩)
  apply Z.mapExt hy.1 hz.1
  intro i iw
  obtain ⟨j,sj⟩ := Z.succ i
  have jw := hw.1.2 _ _ iw sj
  obtain ⟨s,r,sz⟩ := BM.restrict_script Z ((pc _).mp zc) (hw.closed Z jw)
  obtain ⟨U,cyl⟩ := Z.cylinder c s
  have op : OpenIn U c w := ⟨fun v e => ((cyl _).mp e).1,fun v e =>
    ⟨s,⟨_,_,bb,jw,r⟩,((cyl _).mp e).2,fun t tc st => (cyl _).mpr ⟨tc,st⟩⟩⟩
  obtain ⟨V,pre⟩ := pre_exists Z hf.1 U
  obtain ⟨l,ol,cap⟩ := h _ _ op pre
  have xl := ((cap x).mp ((pre.eval hf p).mpr ((cyl _).mpr ⟨zc,sz⟩))).2
  obtain ⟨t,⟨_,k,_,kw,q⟩,tx,v⟩ := ol.2 _ xl
  obtain ⟨n,nw,kn,jn⟩ := Koenig.above_two Z hw kw jw
  obtain ⟨x',z',x'a,p',xx',yz'⟩ := g n nw
  have xc := ca.1 _ x'a
  have tl := v x' xc (BM.sub_of_ag Z q.1 (script Z hw hc xc) (hw.closed Z kw) tx
    (BM.ag_le xx' (hw.transitive Z nw _ kn)))
  have sz' := ((cyl _).mp ((pre.eval hf p').mp ((cap _).mpr ⟨sa _ x'a,tl⟩))).2
  have hz' := script Z hw hc (hf.range p')
  exact BM.ag_trans Z hw hz' jw (BM.ag_le yz' (hw.transitive Z nw j jn))
    (BM.prefix_ag r.1 hz' hz sz' sz) i (BM.succ_hit sj)

#print axioms image_closed
end IU892Transfer
