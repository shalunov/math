import FixedSupport
/-! The literal check image of the union is the support of the
evaluated roster, including all its members in the extension. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

variable {G : Set V.obj} (g : Generic (first V) G)
variable {A : Stock V} {D R I X : V.obj}

theorem image_up (s : V.sub D A.Q) (t : Image V D I) :
    Image (Ext g) ((emb g).j D) ((emb g).j I) := by
  let e := emb g
  intro K
  constructor
  · intro hk
    obtain ⟨H,hH,rfl⟩ := (e.members _ _).mp hk
    obtain ⟨q,hq,u,rfl⟩ := (t _).mp hH
    exact ⟨_,(e.mem _ _).mpr hq,_,e.ordered _ _⟩
  · rintro ⟨w,hw,u,eq⟩
    obtain ⟨q,hq,rfl⟩ := (e.members _ _).mp hw
    obtain ⟨v,H,_,rfl⟩ := split_stock A (s q hq)
    have same := ordered_inj (M := Ext g) ((e.ordered v H).symm.trans eq)
    exact (e.members _ _).mpr ⟨H,(t H).mpr ⟨_,hq,v,rfl⟩,same.2⟩

theorem count_up (c : Count V X) : Count (Ext g) ((emb g).j X) := by
  obtain ⟨k,m,i⟩ := c
  exact ⟨_,lift_map (emb g) m,lift_inj (emb g) m i⟩

theorem support_up (s : V.sub D A.Q) (b : Support A D R I X)
    (l : Roster (Ext g) ((emb g).j D) ((emb g).j R)) :
    let e := emb g
    Support (refresh A g) (e.j D) (e.j R) (e.j I) (e.j X) := by
  let e := emb g
  have t := image_up (A := A) g s b.image
  have u : e.j X = (Ext g).sUnion (e.j I) :=
    (congrArg e.j b.union_eq).trans (old_union (pres V) g I)
  refine ⟨t,(transferSub e _ _).mpr b.hands,count_up g b.small,listed_iff l t,u,?_,
    count_up g b.count,?_⟩
  · rw [← real_image g]
    exact (transferSub e _ _).mpr b.reals
  · intro x
    rw [u]
    exact ((Ext g).laws.union_spec _ _).trans
      (exists_congr fun H => and_congr (listed_iff l t H) Iff.rfl)

theorem mentioned_iff (s : V.sub D A.Q) (b : Support A D R I X)
    (l : Roster (Ext g) ((emb g).j D) ((emb g).j R)) (z : (Ext g).obj) :
    Mentioned (Ext g) ((emb g).j R) z ↔
      ∃ x, V.mem x X ∧ (emb g).j x = z :=
  ((support_up g s b l).inputs z).symm.trans ((emb g).members _ _)

end IU13B2.Dyadic.FixLabels
