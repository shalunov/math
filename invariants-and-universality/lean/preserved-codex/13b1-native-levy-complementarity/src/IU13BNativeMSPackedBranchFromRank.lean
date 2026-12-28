import IU13BNativeMSEligibleVisibleKeys
import IU13BNativeMSPackedRankBranches

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_packed_branch_from_visible_stage_rank
    {π F O J Ω l r I S H T : M.obj}
    (fm : M.Map F M.omega I) (hm : M.Map H S Ω) (zero : M.mem M.empty Ω)
    (visible : ∀ s, M.mem s I → WeakKeyActive M π l r M.omega s M.empty M.one M.two → M.mem s S)
    (bound : ∀ i s A, M.atPair F i s → M.mem s S →
      M.atPair O i A → M.mem (M.app H s) A)
    (factors : ∀ i j s t e f, M.atPair F i s → M.atPair F j t → M.mem s S → M.mem t S →
      e = M.ordered i j → M.atPair J e f →
      ∃ d, M.atPair f (M.app H s) d ∧ M.mem (M.app H t) d)
    (tree : WeakPackedCode M π F O J Ω T) :
    PackedGameBranch M Ω T l r := by
  obtain ⟨R,r⟩ := M.relate M.omega Ω (push F (push H (push S (M.env M.empty))))
    (fun q => ∃ s, M.atPair (q 2) (q 0) s ∧
      ((M.mem s (q 4) ∧ M.atPair (q 3) s (q 1)) ∨ (¬M.mem s (q 4) ∧ q 1 = q 5))) (by sets16410)
  change M.Rel M.omega Ω R (fun i a => ∃ s, M.atPair F i s ∧
    ((M.mem s S ∧ M.atPair H s a) ∨ (¬M.mem s S ∧ a = M.empty))) at r
  obtain ⟨f,fMap,fRead⟩ := select r (by
    intro i iw
    have t := fm.2 _ iw
    by_cases h : M.mem (M.app F i) S
    · have v := hm.2 _ h
      exact ⟨_,v.1,_,t.2,.inl ⟨h,v.2⟩⟩
    · exact ⟨_,zero,_,t.2,.inr ⟨h,rfl⟩⟩)
  have value i s (p : M.atPair F i s) (ss : M.mem s S) :
      M.app f i = M.app H s := by
    have iw := (pair_domain fm p).1
    obtain ⟨s',q,h⟩ := fRead _ iw
    have e : s' = s := (map_at fm q).symm.trans (map_at fm p)
    subst s'
    exact h.elim (fun r => (map_at hm r.2).symm) (fun r => (r.1 ss).elim)
  apply (weak_packed_rank_branch_iff tree).mpr
  refine ⟨f,fMap,fun n a b g nw la rb gm sg => ?_⟩
  have active i (iw : M.mem i n) (a' : WeakActiveIndex M π F a b n i M.empty M.one M.two) :
      ∃ s, M.atPair F i s ∧ M.mem s S := by
    obtain ⟨s,fs,at'⟩ := a'
    exact ⟨_,fs,visible _ (pair_domain fm fs).2
      (weak_key_active_restrict (fun k kw => (la.2 _ kw).symm) (fun k kw => (rb.2 _ kw).symm)
        (M.omega_ord.1 _ nw) at')⟩
  refine ⟨fun i A b iw a o g' => ?_,fun i j k b c e iw jw a a' ee ek gb gc => ?_⟩
  · obtain ⟨s,fs,ss⟩ := active _ iw a
    have q := (map_at fMap (sg _ g')).symm.trans (value _ _ fs ss)
    exact q.symm ▸ bound _ _ _ fs ss o
  · obtain ⟨s,fs,ss⟩ := active _ iw a
    obtain ⟨t,ft,ts⟩ := active _ jw a'
    obtain ⟨d,kd,cd⟩ := factors _ _ _ _ _ _ fs ft ss ts ee ek
    have qb := (map_at fMap (sg _ gb)).symm.trans (value _ _ fs ss)
    have qc := (map_at fMap (sg _ gc)).symm.trans (value _ _ ft ts)
    exact ⟨_,qb.symm ▸ kd,qc.symm ▸ cd⟩

end IU13B1.NativeProjection
