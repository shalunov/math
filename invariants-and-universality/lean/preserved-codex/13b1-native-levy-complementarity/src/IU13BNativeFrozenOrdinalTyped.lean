import IU13BNativeFrozenOrdinalTree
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

theorem frozen_ordinal_tree_typed {π i q A I z B D L K x κ : M.obj}
    (grid : Grid M π) (pair : Pairing M q) (iw : M.mem i M.omega)
    (book : Codebook M A I z B D) (root : M.mem x A) (sign : Bool)
    (bound : M.sub M.omegaOne κ) :
    ∃ F d C, OrdinalGameTree M F d κ C ∧ (∀ a, real M a →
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
  refine ⟨F,d,C,⟨Y,S,T,H,y,sc,tr,rd,j⟩,?_,?_⟩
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
