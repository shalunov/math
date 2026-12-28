import IU13BNativeMSKBTail

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
variable {M : ZFCModel.{0}}

theorem eventual_prefix_agree {F Q H n m a b : M.obj} (wf : words M F) (sub : M.sub Q F) (hH : M.Map H M.omega Q)
    (pa : EventuallyPrefix M M.omega H n a) (pb : EventuallyPrefix M M.omega H m b)
    {i : M.obj} (ai : M.mem i n) (bi : M.mem i m) : M.app a i = M.app b i := by
  obtain ⟨ma,N,Nw,na⟩ := pa
  obtain ⟨mb,L,Lw,lb⟩ := pb
  have joint : ∃ j, M.mem j M.omega ∧ (j = N ∨ M.mem N j) ∧ (j = L ∨ M.mem L j) := by
    rcases M.omega_ord.2.2 _ _ Nw Lw with e|l|l
    · subst L
      exact ⟨N,Nw,.inl rfl,.inl rfl⟩
    · exact ⟨L,Lw,.inr l,.inl rfl⟩
    · exact ⟨N,Nw,.inl rfl,.inr l⟩
  obtain ⟨j,jw,nj,lj⟩ := joint
  have A := na _ jw nj _ (hH.2 _ jw).2
  have B := lb _ jw lj _ (hH.2 _ jw).2
  -- Read both finite prefixes from the same full word.
  have aw := supportMap_iff.mp ma
  have bw := supportMap_iff.mp mb
  obtain ⟨k,_,hk⟩ := (wf _).mp (sub _ (hH.2 _ jw).1)
  exact (map_at hk (A _ (aw.2 _ ai).2)).symm.trans (map_at hk (B _ (bw.2 _ bi).2))

theorem descending_kb_has_branch {F Q H : M.obj} (wf : words M F) (sub : M.sub Q F)
    (pre : ∀ a b, M.mem a F → M.mem b Q → M.sub a b → M.mem a Q) (hH : M.Map H M.omega Q)
    (desc : ∀ i j, M.mem j M.omega → M.mem i j → KBLtWord M (M.app H j) (M.app H i)) :
    ∃ B, M.Map B M.omega M.omega ∧
      ∀ n, M.mem n M.omega → ∃ a, M.Map a n M.omega ∧ M.mem a Q ∧ M.sub a B := by
  have ev : ∀ n, M.mem n M.omega → ∃ a, M.mem a F ∧ EventuallyPrefix M M.omega H n a := by
    refine M.induct (push F (push M.omega (M.env H)))
      (fun q => ∃ a, M.mem a (q 1) ∧ EventuallyPrefix M (q 2) (q 3) (q 0) a)
      (by unfold EventuallyPrefix SupportMap; sets16410) ?_ ?_
    · have em : M.Map M.empty M.empty M.omega :=
        ⟨fun _ h => (M.laws.empty_spec _ h).elim,fun _ h => (M.laws.empty_spec _ h).elim⟩
      exact ⟨M.empty,(wf _).mpr ⟨_,M.laws.infinity.1.1,em⟩,
        supportMap_iff.mpr em,M.empty,M.laws.infinity.1.1,
        fun _ _ _ _ _ _ h => (M.laws.empty_spec _ h).elim⟩
    · intro n nw P
      obtain ⟨w,_,h⟩ := P
      obtain ⟨t,h⟩ := kb_eventual_prefix_step wf sub hH nw desc h
      exact ⟨t,(wf _).mpr ⟨_,M.laws.infinity.1.2 _ nw,supportMap_iff.mp h.1⟩,h⟩
  obtain ⟨E,e⟩ := M.relate M.omega F (push M.omega (M.env H))
    (fun q => EventuallyPrefix M (q 2) (q 3) (q 0) (q 1))
    (by unfold EventuallyPrefix SupportMap; sets16410)
  change M.Rel M.omega F E (fun n a => EventuallyPrefix M M.omega H n a) at e
  obtain ⟨W,wm,wp⟩ := select e ev
  obtain ⟨B,b⟩ := M.relate M.omega M.omega (M.env W)
    (fun q => ∃ t a, t = M.succ (q 0) ∧ M.atPair (q 2) t a ∧ M.atPair a (q 0) (q 1))
    (by sets16410)
  change M.Rel M.omega M.omega B (fun i d => ∃ t a, t = M.succ i ∧
    M.atPair W t a ∧ M.atPair a i d) at b
  obtain ⟨bm,bp⟩ := b.map (by
    intro i iw
    have sw := M.laws.infinity.1.2 _ iw
    have il : M.mem i (M.succ i) := (M.mem_succ _ _).mpr (.inr rfl)
    have w := supportMap_iff.mp (wp _ sw).1
    refine ⟨_,(w.2 _ il).1,⟨_,_,rfl,(wm.2 _ sw).2,(w.2 _ il).2⟩,?_⟩
    rintro x _ ⟨_,a,rfl,wa,ax⟩
    rw [←map_at wm wa] at ax
    exact (map_at w ax).symm)
  refine ⟨B,bm,fun n nw => ?_⟩
  have PN := wp _ nw
  have am := supportMap_iff.mp PN.1
  have save := PN
  obtain ⟨_,N,Nw,pN⟩ := PN
  have wQ := pre _ _ (wm.2 _ nw).1 (hH.2 _ Nw).1 (pN _ Nw (.inl rfl) _ (hH.2 _ Nw).2)
  refine ⟨_,am,wQ,fun z hz => ?_⟩
  obtain ⟨i,hi,rfl⟩ := am.1 _ hz
  have iw := M.omega_ord.1 _ nw _ hi
  obtain ⟨_,a,rfl,wa,ai⟩ := bp _ iw
  rw [←map_at wm wa] at ai
  have app := map_at (supportMap_iff.mp (wp _ (M.laws.infinity.1.2 _ iw)).1) ai
  rw [eventual_prefix_agree wf sub hH save (wp _ (M.laws.infinity.1.2 _ iw)) hi ((M.mem_succ _ _).mpr (.inr rfl)),app]
  exact (bm.2 _ iw).2

end IU13B1.Large
