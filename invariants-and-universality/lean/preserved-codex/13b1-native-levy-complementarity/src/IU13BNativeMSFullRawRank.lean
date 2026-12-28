import IU13BNativeMSRawRank
import IU13BNativeMSFullRawKBWF

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.NativeProjection IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
variable {M : ZFCModel.{0}}

theorem raw_nor_full_support_iff_no_kb_ordinal_rank {κ F d π i q T m n u v b₀ Q R : M.obj}
    (mk : Measurable M κ) (words : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (pair : Pairing M q) (b₀m : M.Map b₀ n M.omega) (nw : M.mem n M.omega)
    (mw : M.sub m M.omega) (grid : Grid M π)
    (h : PassingWords M F π i q T m n u v b₀ Q)
    (r : M.Rel Q Q R (KBLtWord M))
    (trich : ∀ a b, M.mem a Q → M.mem b Q → a = b ∨ M.atPair R a b ∨ M.atPair R b a) :
    (¬RawConstrainedSupport M π i T m n u v b₀) ↔
    ∃ G, M.Map G Q κ ∧ ∀ a b, M.mem a Q → M.mem b Q →
      M.atPair R a b → M.mem (M.app G a) (M.app G b) := by
  constructor
  · intro no
    have qc : M.AtMost Q M.omega := IU16410.ZFCModel.trans
      (sub_bound (fun a aq => ((h a).mp aq).1)) ⟨d,dm,di⟩
    have wf := (raw_nor_kb_wellfounded_full_iff words pair b₀m nw mw grid h r).mpr no
    obtain ⟨G,gm,_,law⟩ := total_kb_order_rank_into_measurable mk qc r trich wf
    exact ⟨G,gm,fun a b aq bq e => (law _ _ aq bq).mpr e⟩
  · rintro ⟨G,gm,law⟩
    apply (raw_nor_kb_wellfounded_full_iff words pair b₀m nw mw grid h r).mp
    intro S sQ ⟨a,as⟩
    obtain ⟨P,hP⟩ := M.cut κ (push S (M.env G))
      (fun q => ∃ x, M.mem x (q 1) ∧ M.atPair (q 2) x (q 0)) (by sets16410)
    change ∀ z, M.mem z P ↔ M.mem z κ ∧ ∃ x, M.mem x S ∧ M.atPair G x z at hP
    have g := gm.2 _ (sQ _ as)
    obtain ⟨z,zP,min⟩ := M.laws.foundation _ (nonempty_set ((hP _).mpr ⟨g.1,_,as,g.2⟩))
    obtain ⟨_,b,bs,gz⟩ := (hP _).mp zP
    refine ⟨b,bs,fun c cs cb => ?_⟩
    have v := gm.2 _ (sQ _ cs)
    exact min _ ((map_at gm gz) ▸ law _ _ (sQ _ cs) (sQ _ bs) cb)
      ((hP _).mpr ⟨v.1,_,cs,v.2⟩)

end IU13B1.Large
