import IU13BNativeFrozenSupportAgreement
import IU13BNativeLevyOrdinalBound
import IU13BNativePackedGameTree

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Large IU11121.Forcing IU11121.Extension

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def FrozenRejects (M : ZFCModel.{0}) (π i A I z B D L K x : M.obj)
    (sign : Bool) (a : M.obj) :=
  ∃ w b r, real M w ∧ M.Map b M.omega M.omega ∧ PutRow M M.omega π i a w r ∧
    FrozenTest M A I z B D L K x sign r b

theorem frozen_rejects_iff_projection {π i q A I z B D L K x Y R S a : M.obj}
    {sign : Bool} (y : Baire M Y)
    (raw : M.Rel (M.power M.omega) Y R (FrozenTest M A I z B D L K x sign))
    (fw : M.Rel (M.power M.omega) Y S (Combined M M.omega M.empty M.one q π i R))
    (pair : Pairing M q) (ar : real M a) :
    FrozenRejects M π i A I z B D L K x sign a ↔ ∃ c, M.mem c Y ∧ M.atPair S a c := by
  constructor
  · rintro ⟨w,b,r,wr,bm,put,test⟩
    obtain ⟨c,cm,t⟩ := tape_encode pair wr bm
    have cy := (y _).mpr cm
    have rr : real M r := (M.laws.power_spec _ _).mpr (fun k h => ((put k).mp h).1)
    exact ⟨c,cy,(fw.2 _ _ ar cy).mpr
      ⟨w,b,r,tape_graph_iff.mpr t,put,(raw.2 _ _ rr ((y _).mpr bm)).mpr test⟩⟩
  · rintro ⟨c,cy,sc⟩
    obtain ⟨w,b,r,t,put,test⟩ := (fw.2 _ _ ar cy).mp sc
    have dec := tape_graph_iff.mp t
    have rr : real M r := (M.laws.power_spec _ _).mpr (fun k h => ((put k).mp h).1)
    exact ⟨w,b,r,dec.1,dec.2.1,put,(raw.2 _ _ rr ((y _).mpr dec.2.1)).mp test⟩

/-- One fixed ground ordinal tree represents the frozen coanalytic body
on ground reals, and its same check-image represents the transported
formula on ALL receiving-model reals under the adequate ordinal bound.
No complementarity of *two* independently supplied frozen bodies and
no determinacy premise is inferred here. -/
theorem frozen_ordinal_tree {π i q A I z B D L K x κ : M.obj}
    (grid : Grid M π) (pair : Pairing M q) (iw : M.mem i M.omega)
    (book : Codebook M A I z B D) (root : M.mem x A) (sign : Bool)
    (bound : M.sub M.omegaOne κ) :
    ∃ C, (∀ a, real M a →
      ((¬FrozenRejects M π i A I z B D L K x sign a) ↔
        ∃ r f, real M r ∧ ReadRankBranch M κ C a r f)) ∧
      (∀ (E : ZFCModel.{0}) (e : Inclusion M E), E.sub E.omegaOne (e.j κ) →
        ∀ a, real E a →
          ((¬FrozenRejects E (e.j π) (e.j i) (e.j A) (e.j I) (e.j z)
              (e.j B) (e.j D) (e.j L) (e.j K) (e.j x) sign a) ↔
            ∃ r f, real E r ∧ ReadRankBranch E (e.j κ) (e.j C) a r f)) := by
  obtain ⟨F,w,d,dm,di,onto⟩ := number_words M
  obtain ⟨W,wf⟩ := tree_set M F d
  obtain ⟨Y,R,y,raw,closed⟩ := frozen_raw_relation (L := L) (K := K) book root sign
  obtain ⟨S,fw,sc,_⟩ := frozen_absorb_real_track_closed pair grid i y closed
  obtain ⟨T,H,C,tr,rd,j,proj⟩ := closed_ordinal_projection_wide w dm di onto wf y sc bound
  refine ⟨C,?_,?_⟩
  · intro a ar
    exact (not_congr (frozen_rejects_iff_projection y raw fw pair ar)).trans (proj a ar)
  · intro E e boundE a ar
    obtain ⟨Y',R',y',raw',closed'⟩ := frozen_raw_relation (L := e.j L) (K := e.j K)
      (codebook_image e book) ((e.mem _ _).mpr root) sign
    obtain ⟨S',fw',sc',_⟩ := frozen_absorb_real_track_closed
      (pairing_image e pair) (grid_up grid e) (e.j i) y' closed'
    have agreement := frozen_fourth_support_agreement e w dm di grid pair iw book root sign
      y y' raw raw' fw fw'
    exact (not_congr (frozen_rejects_iff_projection y' raw' fw' (pairing_image e pair) ar)).trans
      (lifted_ordinal_projection e w dm di onto tr rd j agreement y' sc' boundE ar)

end IU13B1.NativeProjection
