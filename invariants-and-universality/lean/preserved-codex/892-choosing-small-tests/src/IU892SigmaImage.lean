import IU892ClosedImage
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

def ClosedRows (a c w : X) :=
  ∃ F, Graph F w ∧ SeqUnion a F w ∧ ∀ i v, Get F i v → Closed v c w

include Z hw hc in
theorem rows_borel (s : ClosedRows a c w) : BorelSet a c w := by
  obtain ⟨_,g,t,h⟩ := s
  exact BorelSet.seq t g fun _ _ e => closed_borel Z hw hc (h _ _ e)

include Z hw hc ad hm in
theorem full_rows (hd : FullOn mu d c w) :
    ∃ a, ClosedRows a c w ∧ Sub a d ∧ FullOn mu a c w := by
  obtain ⟨W,_,_,hW,words,_⟩ := Pairing.enumerations Z hw
  obtain ⟨K,hK,_⟩ := bijection Z hw
  obtain ⟨F,hF,h⟩ := inner_sequence Z hw ad hc ⟨hW,words⟩ hK d mu
  obtain ⟨a,hu⟩ := Z.collect hF
  obtain ⟨v,q⟩ := Z.diff d a
  obtain ⟨ba,sub,t⟩ := probe_exhausts Z hw ad hc hm hK hd.1.1 hF h hu q
  have nv := (BorelSet.outerNull_iff Z hw hm (hd.1.relative_diff Z ba q)).mp t
  obtain ⟨l,dl⟩ := Z.diff c d
  refine ⟨a,⟨F,hF,hu,fun _ _ g => (h _ _ g).1⟩,sub,ba,?_⟩
  intro b db
  refine null_join Z hw hm nv (hd.2 _ dl) ?_
  intro x
  rw [db x,q x,dl x]
  constructor
  · intro r
    exact (Classical.em (x ∈ₘ d)).imp (fun s => ⟨s,r.2⟩) (fun s => ⟨r.1,s⟩)
  exact fun r => r.elim (fun s => ⟨hd.1.1 x s.1,s.2⟩) (fun s => ⟨s.1,fun e => s.2 (sub x e)⟩)

include Z hw hc in
theorem rows_image (hf : MapTo f d c) (ct : ContinuousOn f d c w)
    (sa : Sub a d) (r : ClosedRows a c w) (h : ImageOf b f a) : ClosedRows b c w := by
  obtain ⟨F,hF,u,t⟩ := r
  obtain ⟨G,g,q⟩ := build Z w (fun v => ∃ l,
    Get (v (par F)) (v fstV) l ∧ ImageOf (v sndV) (v (par f)) l)
    (by apply D.ex; apply D.conj; apply D.Get; apply imageOfD)
    (by intro i iw
        obtain ⟨l,e⟩ := hF.2.1 _ iw
        obtain ⟨p,v⟩ := image_exists Z hf l
        refine ⟨p,⟨l,e,v⟩,?_⟩
        rintro p' ⟨l',e',v'⟩
        obtain rfl := hF.2.2 _ _ _ e' e
        exact Z.ext fun x => (v' x).trans (v x).symm)
  change ∀ i p, Get G i p → ∃ l, Get F i l ∧ ImageOf p f l at q
  refine ⟨G,g,fun y => (h y).trans ⟨?_,?_⟩,?_⟩
  · rintro ⟨x,xa,e⟩
    obtain ⟨i,l,iw,m,xl⟩ := (u x).mp xa
    obtain ⟨p,v⟩ := g.2.1 i iw
    obtain ⟨l',m',s⟩ := q _ _ v
    exact ⟨i,p,iw,v,(s _).mpr ⟨x,hF.2.2 _ _ _ m m' ▸ xl,e⟩⟩
  · rintro ⟨i,p,iw,v,yp⟩
    obtain ⟨l,m,s⟩ := q _ _ v
    obtain ⟨x,xl,e⟩ := (s _).mp yp
    exact ⟨x,(u _).mpr ⟨i,l,iw,m,xl⟩,e⟩
  intro i p v
  obtain ⟨l,m,s⟩ := q _ _ v
  exact image_closed Z hw hc hf ct (t _ _ m)
    (fun x xl => sa x ((u _).mpr ⟨i,l,g.domain v,m,xl⟩)) s

include Z hw hc in
theorem rows_word (h : ClosedRows a c w) (hs : Word s w) (y : Cylinder b s a) :
    ClosedRows b c w := by
  obtain ⟨F,hF,u,t⟩ := h
  obtain ⟨G,g,q⟩ := build Z w (fun v => ∃ l,
    Get (v (par F)) (v fstV) l ∧ Cylinder (v sndV) (v (par s)) l)
    (by apply D.ex; apply D.conj; apply D.Get; apply D.Cylinder)
    (by intro i iw
        obtain ⟨l,e⟩ := hF.2.1 _ iw
        obtain ⟨p,v⟩ := Z.cylinder l s
        refine ⟨p,⟨l,e,v⟩,?_⟩
        rintro p' ⟨l',e',v'⟩
        obtain rfl := hF.2.2 _ _ _ e' e
        exact Z.ext fun x => (v' x).trans (v x).symm)
  change ∀ i p, Get G i p → ∃ l, Get F i l ∧ Cylinder p s l at q
  refine ⟨G,g,fun x => (y x).trans ⟨?_,?_⟩,?_⟩
  · rintro ⟨xa,sx⟩
    obtain ⟨i,l,iw,m,xl⟩ := (u x).mp xa
    obtain ⟨p,v⟩ := g.2.1 i iw
    obtain ⟨l',m',z⟩ := q _ _ v
    exact ⟨i,p,iw,v,(z _).mpr ⟨hF.2.2 _ _ _ m m' ▸ xl,sx⟩⟩
  · rintro ⟨i,p,iw,v,xp⟩
    obtain ⟨l,m,z⟩ := q _ _ v
    exact ⟨(u _).mpr ⟨i,l,iw,m,((z _).mp xp).1⟩,((z _).mp xp).2⟩
  intro i p v
  obtain ⟨l,m,z⟩ := q _ _ v
  exact closed_cylinder Z hw hc (t _ _ m) hs z

#print axioms full_rows
#print axioms rows_image
#print axioms rows_word
end IU892Transfer
