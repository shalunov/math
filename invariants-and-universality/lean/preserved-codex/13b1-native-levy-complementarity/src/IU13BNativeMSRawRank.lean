import IU13BNativeMSRawKBWF
import RelayInternalMostowskiNative

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.NativeProjection IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
variable {M : ZFCModel.{0}}

theorem total_kb_order_rank_into_measurable {κ Q R : M.obj}
    (mk : Measurable M κ) (qc : M.AtMost Q M.omega)
    (r : M.Rel Q Q R (KBLtWord M))
    (trich : ∀ a b, M.mem a Q → M.mem b Q → a = b ∨ M.atPair R a b ∨ M.atPair R b a)
    (wf : InternallyWellFounded M Q R) :
    ∃ G, M.Map G Q κ ∧ M.InjOn G Q ∧
      ∀ a b, M.mem a Q → M.mem b Q →
        (M.mem (M.app G a) (M.app G b) ↔ M.atPair R a b) := by
  have no a (aq : M.mem a Q) : ¬M.atPair R a a := fun aa =>
    kb_word_irrefl a ((r.2 _ _ aq aq).mp aa)
  have sep : ∀ a b, M.mem a Q → M.mem b Q → a ≠ b →
      ∃ z, M.mem z Q ∧
        ((M.atPair R z a ∧ ¬M.atPair R z b) ∨ (M.atPair R z b ∧ ¬M.atPair R z a)) := by
    intro a b ha hb ne
    rcases trich _ _ ha hb with eq|ab|ba
    · exact (ne eq).elim
    · exact ⟨a,ha,.inr ⟨ab,no _ ha⟩⟩
    · exact ⟨b,hb,.inl ⟨ba,no _ hb⟩⟩
  obtain ⟨T,G,gm,onto,inj,tt,law⟩ := actual_internal_mostowski wf sep
  have ot : M.Ordinal T := by
    refine ⟨tt,?_,?_⟩
    · intro x tx y yx z zy
      obtain ⟨a,aq,rfl⟩ := onto _ tx
      obtain ⟨b,bq,rfl⟩ := onto _ (tt _ tx _ yx)
      obtain ⟨c,cq,rfl⟩ := onto _ (tt _ (tt _ tx _ yx) _ zy)
      exact (law _ _ cq aq).mpr ((r.2 _ _ cq aq).mpr
        (kb_word_trans ((r.2 _ _ cq bq).mp ((law _ _ cq bq).mp zy))
          ((r.2 _ _ bq aq).mp ((law _ _ bq aq).mp yx))))
    · intro x y hx hy
      obtain ⟨a,aq,rfl⟩ := onto _ hx
      obtain ⟨b,bq,rfl⟩ := onto _ hy
      exact (trich _ _ aq bq).elim (fun e => .inl (congrArg (M.app G) e))
        (fun E => E.elim (fun e => .inr (.inl ((law _ _ aq bq).mpr e)))
          (fun e => .inr (.inr ((law _ _ bq aq).mpr e))))
  obtain ⟨J,jm,ji,_,_⟩ := inverse gm inj onto
  have Tc : M.AtMost T M.omega := IU16410.ZFCModel.trans ⟨J,jm,ji⟩ qc
  have hk := mk.1.1
  have tk : M.sub T κ := by
    rcases ord_compare hk ot with t | t
    · exact t
    · exact (smaller mk.1 mk.2.1
        (IU16410.ZFCModel.trans (sub_bound (ot.1 _ t)) Tc)).elim
  exact ⟨G,⟨gm.1,fun a aq => ⟨tk _ (gm.2 _ aq).1,(gm.2 _ aq).2⟩⟩,inj,law⟩

theorem raw_nor_support_iff_no_kb_ordinal_rank {κ F d π i q T m n u v b₀ Q R : M.obj}
    (mk : Measurable M κ) (words : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (pair : Pairing M q) (b₀m : M.Map b₀ n M.omega) (nw : M.mem n M.omega)
    (mw : M.mem m M.omega) (grid : Grid M π)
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
    have wf := (raw_nor_kb_wellfounded_iff words pair b₀m nw mw grid h r).mpr no
    obtain ⟨G,gm,_,law⟩ := total_kb_order_rank_into_measurable mk qc r trich wf
    exact ⟨G,gm,fun a b aq bq e => (law _ _ aq bq).mpr e⟩
  · rintro ⟨G,gm,law⟩
    apply (raw_nor_kb_wellfounded_iff words pair b₀m nw mw grid h r).mp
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
