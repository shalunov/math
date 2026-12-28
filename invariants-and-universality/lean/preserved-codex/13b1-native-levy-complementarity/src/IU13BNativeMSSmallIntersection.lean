import IU13BNativeMSFiniteSize
import IU13B1Homogeneous

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem small_family_intersection {k U I F : M.obj} (hU : Ultra M k U)
    (size : Small M k I) (fm : M.Map F I U) :
    ∃ Y, M.mem Y U ∧ ∀ i, M.mem i I → M.sub Y (M.app F i) := by
  obtain ⟨R,r⟩ := M.relate I k (M.env F)
    (fun q => ∃ A, M.atPair (q 2) (q 0) A ∧ M.mem (q 1) A) (by sets16410)
  change M.Rel I k R (fun i a => ∃ A, M.atPair F i A ∧ M.mem a A) at r
  obtain ⟨Y,hY,rows⟩ := rows_small hU.toBase hU.homogeneous size R
  refine ⟨Y,hY,fun i hi a ha => ?_⟩
  have f := fm.2 _ hi
  obtain ⟨Z,hZ,zy,zf⟩ := hU.inter _ _ hY f.1
  obtain ⟨b,hb,_⟩ := hU.free _ hZ M.empty
  have rb := (r.2 _ _ hi (hU.sets _ hY _ (zy _ hb))).mpr ⟨_,f.2,zf _ hb⟩
  have ra := (rows _ hi _ _ (zy _ hb) ha).mp rb
  obtain ⟨B,fb,ab⟩ := (r.2 _ _ hi (hU.sets _ hY _ ha)).mp ra
  exact (map_at fm fb).symm ▸ ab

theorem finite_word_max_below {D : M.obj} (o : M.Ordinal D) (inh : ∃ x, M.mem x D) :
    ∀ n, M.mem n M.omega → ∀ a, M.Map a n D →
      ∃ d, M.mem d D ∧ ∀ i, M.mem i n →
        M.app a i = d ∨ M.mem (M.app a i) d := by
  have ind : ∀ n, M.mem n M.omega → ∀ a, SupportMap M a n D →
      ∃ d, M.mem d D ∧ ∀ i v, M.mem i n → M.atPair a i v →
        v = d ∨ M.mem v d := by
    refine M.induct (M.env D) (fun s => ∀ a, SupportMap M a (s 0) (s 1) →
      ∃ d, M.mem d (s 1) ∧ ∀ i v, M.mem i (s 0) → M.atPair a i v →
        v = d ∨ M.mem v d) (by unfold SupportMap; sets16410) ?_ ?_
    · intro a am
      obtain ⟨d,hd⟩ := inh
      exact ⟨d,hd,fun i _ hi _ => (M.laws.empty_spec i hi).elim⟩
    · intro n nw ih a aS
      have am := supportMap_iff.mp aS
      obtain ⟨b,bm,sub⟩ := exact_prefix_graph am
      obtain ⟨d,dD,bound⟩ := ih _ (supportMap_iff.mpr bm)
      have ad := am.2 _ ((M.mem_succ _ _).mpr (.inr rfl))
      have p i v (in' : M.mem i n) (av : M.atPair a i v) :
          v = d ∨ M.mem v d := by
        have ak := map_at am (sub _ (bm.2 _ in').2)
        exact map_at am av ▸ (ak ▸ bound _ _ in' (bm.2 _ in').2)
      rcases o.2.2 _ _ dD ad.1 with eql|lt|lt
      · exact ⟨d,dD,fun i v hi av => ((M.mem_succ _ _).mp hi).elim
          (fun hi => p _ _ hi av) (fun e => .inl ((map_at am (e ▸ av)).symm.trans eql.symm))⟩
      · refine ⟨M.app a n,ad.1,fun i v hi av => ?_⟩
        rcases (M.mem_succ _ _).mp hi with in'|rfl
        · apply Or.inr
          exact (p _ _ in' av).elim (fun e => e.symm ▸ lt)
            (fun e => o.2.1 _ ad.1 _ lt _ e)
        · exact .inl (map_at am av).symm
      · exact ⟨d,dD,fun i v hi av => ((M.mem_succ _ _).mp hi).elim
          (fun hi => p _ _ hi av) (fun e => .inr ((map_at am (e ▸ av)) ▸ lt))⟩
  exact fun n nw a am => by
    obtain ⟨d,hd,h⟩ := ind _ nw _ (supportMap_iff.mpr am)
    exact ⟨d,hd,fun i hi => h _ _ hi (am.2 _ hi).2⟩

end IU13B1.Large
