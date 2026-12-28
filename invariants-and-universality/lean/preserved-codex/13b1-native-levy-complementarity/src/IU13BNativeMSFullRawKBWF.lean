import IU13BNativeMSRawKBWF
import IU13BNativeMSFullRawBranch

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B1.NativeProjection IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
variable {M : ZFCModel.{0}}

theorem raw_nor_kb_wellfounded_of_no_full_support {F π i q T m n u v b₀ Q R : M.obj}
    (words : words M F) (pair : Pairing M q)
    (b₀m : M.Map b₀ n M.omega) (nw : M.mem n M.omega) (mw : M.sub m M.omega)
    (grid : Grid M π) (h : PassingWords M F π i q T m n u v b₀ Q)
    (r : M.Rel Q Q R (KBLtWord M))
    (non : ¬RawConstrainedSupport M π i T m n u v b₀) : InternallyWellFounded M Q R := by
  classical
  by_contra bad
  obtain ⟨B,H,sub,hm,one⟩ := internal_descending_sequence bad
  have mH : M.Map H M.omega Q := ⟨hm.1,fun j jW => ⟨sub _ (hm.2 _ jW).1,(hm.2 _ jW).2⟩⟩
  have dom {a b} (e : M.atPair R a b) : M.mem a Q ∧ M.mem b Q := by
    obtain ⟨x,y,xq,yq,p⟩ := r.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) p
    exact ⟨xq,yq⟩
  have tr a b c (ab : M.atPair R a b) (bc : M.atPair R b c) : M.atPair R a c :=
    (r.2 _ _ (dom ab).1 (dom bc).2).mpr
      (kb_word_trans ((r.2 _ _ (dom ab).1 (dom ab).2).mp ab)
        ((r.2 _ _ (dom bc).1 (dom bc).2).mp bc))
  have all := internal_order_descent_all mH tr one
  obtain ⟨B',mB,pB⟩ := descending_kb_has_branch words (fun a aQ => ((h _).mp aQ).1)
    (passingWords_prefix words h) mH (fun i j jw ij =>
      (r.2 _ _ (mH.2 _ jw).1 (mH.2 _ (M.omega_ord.1 _ jw _ ij)).1).mp (all _ jw _ ij))
  apply non
  apply (passingWords_branch_for_full_input words pair b₀m nw mw grid h).mp
  refine ⟨B',mB,fun j jw => ?_⟩
  obtain ⟨a,ma,aq,asub⟩ := pB _ jw
  exact ⟨a,ma,asub,aq⟩

theorem raw_nor_kb_wellfounded_full_iff {F π i q T m n u v b₀ Q R : M.obj}
    (words : words M F) (pair : Pairing M q)
    (b₀m : M.Map b₀ n M.omega) (nw : M.mem n M.omega) (mw : M.sub m M.omega)
    (grid : Grid M π) (h : PassingWords M F π i q T m n u v b₀ Q)
    (r : M.Rel Q Q R (KBLtWord M)) :
    InternallyWellFounded M Q R ↔ ¬RawConstrainedSupport M π i T m n u v b₀ := by
  refine ⟨fun wf support => ?_,raw_nor_kb_wellfounded_of_no_full_support words pair b₀m nw mw grid h r⟩
  obtain ⟨B,bm,branch⟩ := (passingWords_branch_for_full_input words pair b₀m nw mw grid h).mpr support
  obtain ⟨P,hP⟩ := M.cut Q (M.env B) (fun s => M.sub (s 0) (s 1)) (by sets16410)
  change ∀ a, M.mem a P ↔ M.mem a Q ∧ M.sub a B at hP
  obtain ⟨a,_,ab,aq⟩ := branch _ M.laws.infinity.1.1
  obtain ⟨a,ap,first⟩ := wf P (fun a ap => ((hP a).mp ap).1) ⟨a,(hP _).mpr ⟨aq,ab⟩⟩
  obtain ⟨aq,ab⟩ := (hP a).mp ap
  obtain ⟨l,lw,am⟩ := (words _).mp ((h _).mp aq).1
  obtain ⟨t,tm,tb,tq⟩ := branch _ (M.laws.infinity.1.2 _ lw)
  have sub : M.sub a t := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := am.1 _ hz
    have te := (tm.2 _ ((M.mem_succ _ _).mpr (.inl hi))).2
    have p := map_at bm (ab _ (am.2 _ hi).2)
    have q := map_at bm (tb _ te)
    rw [p.symm.trans q]
    exact te
  have ne : a ≠ t := by
    intro e
    have ee : l = M.succ l := word_length_unique (e ▸ am) tm
    have hl : M.mem l (M.succ l) := (M.mem_succ _ _).mpr (.inr rfl)
    exact not_self M l (by rw [←ee] at hl; exact hl)
  exact first t ((hP _).mpr ⟨tq,tb⟩) ((r.2 _ _ tq aq).mpr
    (kb_word_prefix (M.laws.infinity.1.2 _ lw) lw tm am sub ne))

end IU13B1.Large
