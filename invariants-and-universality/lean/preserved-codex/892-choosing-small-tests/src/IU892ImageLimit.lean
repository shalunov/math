import IU892ExactPush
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

def Near (f a y i x : X) := ∃ u v, u ∈ₘ a ∧ Get f u v ∧ AgreeBefore x u i ∧ AgreeBefore y v i

theorem nearD {α : Type*} (f a y i x : α) :
    D fun v : α → X => Near (v f) (v a) (v y) (v i) (v x) := by
  unfold Near
  apply D.ex; apply D.ex; apply D.conj; apply D.atom; apply D.conj; apply D.Get
  apply D.conj; apply D.AgreeBefore; apply D.AgreeBefore

include Z hw hc in
theorem limit_input (ca : Closed a c w)
    (lev : ∀ i, i ∈ₘ w → ∃ u v, u ∈ₘ a ∧ Get f u v ∧ AgreeBefore y v i) :
    ∃ x, x ∈ₘ a ∧ ∀ i, i ∈ₘ w → Near f a y i x := by
  obtain ⟨b,hb,H⟩ := id hc
  have bw : b ∈ₘ w := by
    obtain ⟨z,o,hz,ho,t⟩ := hb
    obtain ⟨l,hl,lw⟩ := hw.1.1
    obtain rfl := Z.uniqEmpty hl hz
    exact hw.1.2 _ _ (hw.1.2 _ _ lw ho) t
  obtain ⟨r,hr⟩ := Z.maps w w
  obtain ⟨p,hp⟩ := Z.product w r
  obtain ⟨q,_,hq⟩ := Z.relation hp
    (fun e => Near (e (par f)) (e (par a)) (e (par y)) (e fstV) (e sndV)) (by apply nearD)
  change ∀ i x, Get q i x ↔ i ∈ₘ w ∧ x ∈ₘ r ∧ Near f a y i x at hq
  have digit (i j x l : X) (iw : i ∈ₘ w) (ij : i ∈ₘ j) (qx : Get q j x)
      (get : Get x i l) : l ∈ₘ b := by
    obtain ⟨u,_,ua,_,xu,_⟩ := ((hq _ _).mp qx).2.2
    have m := (H u).mp (ca.1 _ ua)
    obtain ⟨v,e⟩ := m.total iw
    exact (xu i ij _ _ get e).symm ▸ m.range e
  obtain ⟨x,hx,g⟩ := Koenig.branch Z hw q (by
    intro i iw
    obtain ⟨u,v,ua,e,t⟩ := lev i iw
    have hu := script Z hw hc (ca.1 _ ua)
    exact ⟨u,hu,(hq _ _).mpr ⟨iw,(hr _).mpr hu,u,v,ua,e,BM.ag_self hu i,t⟩⟩)
    (by intro j u jw _ h i ij
        obtain ⟨_,ur,x,v,xa,e,t,s⟩ := (hq _ _).mp h
        have l := hw.transitive Z jw _ ij
        exact (hq _ _).mpr ⟨hw.closed Z jw _ ij,ur,x,v,xa,e,BM.ag_le t l,BM.ag_le s l⟩)
    (by intro i u t iw hu ht h z
        obtain ⟨_,_,x,v,xa,e,l,s⟩ := (hq _ _).mp h
        exact (hq _ _).mpr ⟨iw,(hr _).mpr ht,x,v,xa,e,
          BM.ag_trans Z hw hu iw (BM.ag_symm z) l,s⟩)
    (fun i iw => ⟨b,bw,fun j _ ij x l _ t e => digit i j x l iw ij t e⟩)
  have xc : x ∈ₘ c := by
    refine (H x).mpr ⟨hx.1,?_⟩
    intro i l t
    have iw := hx.1.domain t
    obtain ⟨j,s⟩ := Z.succ i
    exact digit i j x l iw (BM.succ_hit s) (g _ (hw.1.2 _ _ iw s)) t
  have near (i : X) (iw : i ∈ₘ w) := ((hq _ _).mp (g i iw)).2.2
  refine ⟨x,?_,near⟩
  by_contra xa
  obtain ⟨ac,d,t,o⟩ := ca
  obtain ⟨s,⟨_,i,_,iw,hs⟩,sx,v⟩ := o.2 x ((t _).mpr ⟨xc,xa⟩)
  obtain ⟨u,_,ua,_,xu,_⟩ := near i iw
  have uc := ((t u).mp (v u (ac _ ua)
    (BM.sub_of_ag Z hs.1 (script Z hw hc (ac _ ua))
      (hw.closed Z iw) sx xu))).2
  exact uc ua

#print axioms limit_input
end IU892Transfer
