import IU13BNativePartialCantorBaireTape

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

variable {M : ZFCModel.{0}} {q n c₀ w₀ b₀ w b d : M.obj}

private theorem patch_baire_prefix
    (nw : M.mem n M.omega) (cm : M.Map c₀ n M.omega) (dm : M.Map d M.omega M.omega) :
    ∃ c, M.Map c M.omega M.omega ∧ M.sub c₀ c ∧
      ∀ j, M.mem j M.omega → ¬M.mem j n → M.app c j = M.app d j := by
  obtain ⟨c,r⟩ := M.relate M.omega M.omega (push n (push c₀ (M.env d)))
    (fun s => (M.mem (s 0) (s 2) ∧ M.atPair (s 3) (s 0) (s 1)) ∨
      (¬M.mem (s 0) (s 2) ∧ M.atPair (s 4) (s 0) (s 1))) (by sets16410)
  change M.Rel M.omega M.omega c (fun j k => M.mem j n ∧ M.atPair c₀ j k ∨
    ¬M.mem j n ∧ M.atPair d j k) at r
  obtain ⟨cm',read⟩ := r.map (fun j jw => by
    by_cases jn : M.mem j n
    · exact ⟨_,(cm.2 _ jn).1,.inl ⟨jn,(cm.2 _ jn).2⟩,fun v _ t => by
        rcases t with ⟨_,x⟩|⟨h,_⟩
        · exact (map_at cm x).symm
        · exact (h jn).elim⟩
    · exact ⟨_,(dm.2 _ jw).1,.inr ⟨jn,(dm.2 _ jw).2⟩,fun v _ t => by
        rcases t with ⟨h,_⟩|⟨_,x⟩
        · exact (jn h).elim
        · exact (map_at dm x).symm⟩)
  refine ⟨c,cm',?_,?_⟩
  · intro u uc
    obtain ⟨j,jn,rfl⟩ := cm.1 _ uc
    exact (r.2 _ _ (M.omega_ord.1 _ nw _ jn) (cm.2 _ jn).1).mpr (.inl ⟨jn,uc⟩)
  · intro j jw jn
    rcases read _ jw with ⟨h,_⟩|⟨_,p⟩
    · exact (jn h).elim
    · exact (map_at dm p).symm

private theorem agreement_pair_at {c d j a k U W : M.obj} (cm : M.Map c U M.omega)
    (dm : M.Map d W M.omega) (ju : M.mem j U) (jw : M.mem j W)
    (eq : M.app c j = M.app d j) :
    PairAt M q c j a k ↔ PairAt M q d j a k := by
  constructor
  · rintro ⟨u,v,e,cv,qv⟩
    have v' := eq.symm.trans (map_at cm cv)
    exact ⟨u,v,e,v' ▸ (dm.2 _ jw).2,qv⟩
  · rintro ⟨u,v,e,cv,qv⟩
    have v' := eq.trans (map_at dm cv)
    exact ⟨u,v,e,v' ▸ (cm.2 _ ju).2,qv⟩

private theorem agreement_tape_read {c d j k U W : M.obj}
    (cm : M.Map c U M.omega) (dm : M.Map d W M.omega)
    (ju : M.mem j U) (jw : M.mem j W) (eq : M.app c j = M.app d j) :
    TapeRead M q c j k ↔ TapeRead M q d j k := by
  unfold TapeRead
  exact or_congr (exists_congr fun _ => agreement_pair_at cm dm ju jw eq)
    (and_congr_left fun _ => not_congr (exists_congr fun _ =>
      exists_congr fun _ => agreement_pair_at cm dm ju jw eq))

/-- Preserve literally the supplied finite scalar tape, including
its default-encoded numbers, while completing its two genuine tracks.
The only conditions are exact compatibility of the desired decoded
Cantor/Baire values with the given original internal prefix. -/
theorem partialTape_extend (p : Pairing M q) (nw : M.mem n M.omega)
    (cm : M.Map c₀ n M.omega) (part : PartialTape M q n c₀ w₀ b₀)
    (wr : real M w) (bm : M.Map b M.omega M.omega)
    (bits : same M n w w₀) (values : M.sub b₀ b) :
    ∃ c, M.Map c M.omega M.omega ∧ M.sub c₀ c ∧ Tape M q c w b := by
  obtain ⟨d,dm,exact'⟩ := tape_encode p wr bm
  obtain ⟨c,cc,sc,away⟩ := patch_baire_prefix nw cm dm
  refine ⟨c,cc,sc,wr,bm,?_,?_⟩
  · intro j jw
    by_cases jn : M.mem j n
    · have e := map_at cc (sc _ (cm.2 _ jn).2)
      exact (bits _ jn).trans ((part.2.2.1 _ jn).trans
        (exists_congr fun _ => agreement_pair_at cm cc jn jw e.symm))
    · exact (exact'.2.2.1 _ jw).trans
        (exists_congr fun _ => agreement_pair_at dm cc jw jw (away _ jw jn).symm)
  · intro j jw
    by_cases jn : M.mem j n
    · have eq := map_at bm (values _ (part.2.1.2 _ jn).2)
      rw [eq]
      exact (agreement_tape_read cm cc jn jw (map_at cc (sc _ (cm.2 _ jn).2)).symm).mp (part.2.2.2 _ jn)
    · exact (agreement_tape_read dm cc jw jw (away _ jw jn).symm).mp (exact'.2.2.2 _ jw)

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
