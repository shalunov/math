import DouchaResidueTransfer16410

/-! The actual maximal model-finite residue component surrounding a
row, with its last exterior anchor and legal directed adjacencies. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 43000000
set_option maxRecDepth 14000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

private theorem anti_index {a b : M.obj} (hw : M.mem b M.omega) (h : M.mem a b) : ¬M.mem b a :=
  fun q => not_self M _ (M.omega_ord.2.1 _ hw _ h _ q)

theorem residue_component_of_row {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t i : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (tn : M.mem t N) (res : NodeResidue M N depth paths lo hi t i) :
    ∃ a b, ResidualComponent M n (NodeResidue M N depth paths lo hi t) a b ∧
      M.mem i b ∧ ¬M.mem i a := by
  classical
  let R := NodeResidue M N depth paths lo hi t
  let E := push M.empty (push N (push depth (push paths (push lo (push hi (M.env t))))))
  have test (j : M.obj) : RawResidue M M.empty N depth paths lo hi t j ↔ R j :=
    raw_residue_iff U T tn
  have iN := insertion_residue_row hn T tn res
  have iw := M.omega_ord.1 _ hn _ iN
  have hs := M.laws.infinity.1.2 n hn
  have noN : ¬R n := fun h => not_self M _ (insertion_residue_row hn T tn h)
  obtain ⟨F,HF⟩ := M.cut (M.succ n) (push i E)
    (fun e => ¬M.mem (e 0) (e 1) ∧ ¬RawResidue M (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 0))
    ((D.atom M 0 1).neg.both (dRawResidue M 2 3 4 5 6 7 8 0).neg)
  change ∀ j, M.mem j F ↔ M.mem j (M.succ n) ∧ ¬M.mem j i ∧
    ¬RawResidue M M.empty N depth paths lo hi t j at HF
  have FR (j : M.obj) : M.mem j F ↔ M.mem j (M.succ n) ∧ ¬M.mem j i ∧ ¬R j := by
    rw [HF j,test j]
  have nF := (FR n).mpr ⟨(M.mem_succ _ _).mpr (.inr rfl),anti_index hn iN,noN⟩
  obtain ⟨b,bF,Fmin⟩ := M.laws.foundation F (nonempty_set nF)
  obtain ⟨bS,bi,badB⟩ := (FR b).mp bF
  have bw := M.omega_ord.1 _ hs _ bS
  have ib : M.mem i b := by
    rcases M.omega_ord.2.2 _ _ iw bw with eq|h|h
    · exact (badB (eq ▸ res)).elim
    · exact h
    · exact (bi h).elim
  have right (j : M.obj) (jb : M.mem j b) (ji : ¬M.mem j i) : R j := by
    apply Classical.byContradiction
    intro bad
    have jn := collapse_cut_below hn bS jb
    exact Fmin j jb ((FR j).mpr ⟨(M.mem_succ _ _).mpr (.inl jn),ji,bad⟩)
  obtain ⟨A,HA⟩ := M.cut i E
    (fun e => ¬RawResidue M (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 0))
    (dRawResidue M 1 2 3 4 5 6 7 0).neg
  change ∀ j, M.mem j A ↔ M.mem j i ∧ ¬RawResidue M M.empty N depth paths lo hi t j at HA
  have AR (j : M.obj) : M.mem j A ↔ M.mem j i ∧ ¬R j := by rw [HA j,test j]
  have before : ∃ a, CutLE M a i ∧ (∀ j, M.mem j i → ¬M.mem j a → R j) ∧
      ∀ j, a = M.succ j → ¬R j := by
    by_cases non : ∃ j, M.mem j A
    · obtain ⟨z,zA,max⟩ := greatest_bounded_natural iw (fun j h => ((AR j).mp h).1) non
      obtain ⟨zi,zBad⟩ := (AR z).mp zA
      have zw := M.omega_ord.1 _ iw _ zi
      refine ⟨M.succ z,collapse_succ_le iw zi,?_,?_⟩
      · intro j ji notBefore
        apply Classical.byContradiction
        intro bad
        exact notBefore ((M.mem_succ _ _).mpr ((max j ((AR j).mpr ⟨ji,bad⟩)).elim Or.inr Or.inl))
      · intro j eq jR
        have jmem : M.mem j (M.succ z) := eq.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
        have jw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ zw) _ jmem
        exact zBad ((succ_inj M zw jw eq).symm ▸ jR)
    · have le : CutLE M M.empty i := by
        rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 iw with eq|lt|bad
        · exact .inl eq
        · exact .inr lt
        · exact (M.laws.empty_spec _ bad).elim
      exact ⟨M.empty,le,fun j ji _ => Classical.byContradiction (fun bad => non ⟨j,(AR j).mpr ⟨ji,bad⟩⟩),
        fun j eq _ => M.succ_ne _ eq.symm⟩
  obtain ⟨a,ai,left,prev⟩ := before
  have an : M.mem a n := ai.elim (fun eq => eq.symm ▸ iN) (fun h => M.omega_ord.2.1 _ hn _ iN _ h)
  have ab : M.mem a b := ai.elim (fun eq => eq.symm ▸ ib) (fun h => M.omega_ord.2.1 _ bw _ ib _ h)
  have notBelow : ¬M.mem i a := ai.elim (fun eq h => not_self M _ (eq ▸ h)) (anti_index iw)
  refine ⟨a,b,⟨an,bS,ab,?_,prev,badB⟩,ib,notBelow⟩
  intro j jb notJ
  by_cases ji : M.mem j i
  · exact left j ji notJ
  · exact right j jb ji

theorem residue_component_last_exterior
    {n flags N depth paths lo hi t a b : M.obj}
    (hn : M.mem n M.omega) (F : M.Map flags n M.two)
    (Bal : ResidueComponentLaw M n flags N depth paths lo hi)
    (nonroot : ∃ z, M.mem z N ∧ z ≠ M.empty) (tn : M.mem t N)
    (C : ResidualComponent M n (NodeResidue M N depth paths lo hi t) a b) :
    ∃ s, M.mem s b ∧ ¬M.mem s a ∧ M.app flags s ≠ M.empty ∧
      ∀ j, M.mem j b → ¬M.mem j a → M.app flags j ≠ M.empty → CutLE M j s := by
  obtain ⟨s,hb,ha,p⟩ := Bal nonroot t tn a b C
  obtain ⟨A,H⟩ := M.cut b (push a (push flags (M.env M.empty)))
    (fun e => ¬M.mem (e 0) (e 1) ∧ ¬M.atPair (e 2) (e 0) (e 3))
    ((D.atom M 0 1).neg.both (D.atPair M 2 0 3).neg)
  change ∀ j, M.mem j A ↔ M.mem j b ∧ ¬M.mem j a ∧ ¬M.atPair flags j M.empty at H
  have exact' (j : M.obj) : M.mem j A ↔ M.mem j b ∧ ¬M.mem j a ∧ M.app flags j ≠ M.empty := by
    rw [H j]
    constructor
    · rintro ⟨jb,ja,n⟩
      exact ⟨jb,ja,fun eq => n (eq ▸ (F.2 _ (collapse_cut_below hn C.hiBound jb)).2)⟩
    · rintro ⟨jb,ja,n⟩
      exact ⟨jb,ja,fun eq => n (map_at F eq)⟩
  obtain ⟨v,va,last⟩ := greatest_bounded_natural (M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ C.hiBound)
    (fun j h => ((exact' j).mp h).1) ⟨s,(exact' s).mpr ⟨hb,ha,p⟩⟩
  obtain ⟨vb,vna,vext⟩ := (exact' v).mp va
  exact ⟨v,vb,vna,vext,fun j jb ja nz => last j ((exact' j).mpr ⟨jb,ja,nz⟩)⟩

/-- Any two rows in one actual component can be joined toward the
specified in-component anchor, without crossing a node seam. -/
theorem residue_component_neighbors {n a b i s : M.obj} {R : M.obj → Prop}
    (hn : M.mem n M.omega) (C : ResidualComponent M n R a b)
    (ib : M.mem i b) (ia : ¬M.mem i a) (sb : M.mem s b) (sa : ¬M.mem s a) :
    (M.mem i s → R i ∧ R (M.succ i)) ∧
    (M.mem s i → ∃ j, i = M.succ j ∧ R j ∧ R i) := by
  have bw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ C.hiBound
  have iw := M.omega_ord.1 _ bw _ ib
  have sw := M.omega_ord.1 _ bw _ sb
  have aw := M.omega_ord.1 _ hn _ C.loBound
  refine ⟨fun is => ⟨C.every i ib ia,?_⟩,?_⟩
  · have js := collapse_succ_le sw is
    have jb := js.elim (fun eq => eq.symm ▸ sb) (fun h => M.omega_ord.2.1 _ bw _ sb _ h)
    exact C.every _ jb (fun h => ia (M.omega_ord.2.1 _ aw _ h _ ((M.mem_succ _ _).mpr (.inr rfl))))
  · intro si
    obtain ⟨j,jw,eq⟩ := (M.pred i iw).resolve_left (nonempty_set si)
    have ji : M.mem j i := eq.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
    have jb := M.omega_ord.2.1 _ bw _ ib _ ji
    have na : ¬M.mem j a := by
      intro ja
      rcases (M.mem_succ _ _).mp (eq ▸ si) with sj|sj
      · exact sa (M.omega_ord.2.1 _ aw _ ja _ sj)
      · exact sa (sj.symm ▸ ja)
    exact ⟨j,eq,C.every j jb na,C.every i ib ia⟩

end IU16410.DouchaMixed

