import IU845Law

namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w a b i j Y U s : M}

/-- Induction uses Separation in the model, even for nonstandard omega. -/
theorem ZF.omegaInd (Z : ZF M) (hw : Omega w) (P : M → Prop)
    (hP : D (fun v : Fin 1 → M => P (v 0)))
    (base : ∀ z, EmptySet z → P z)
    (step : ∀ k, k ∈ₘ w → P k → ∀ l, Succ k l → P l) :
    ∀ k, k ∈ₘ w → P k := by
  obtain ⟨A,hA⟩ := Z.sep w P hP
  have h : InductiveSet A := by
    obtain ⟨z,hz,hzw⟩ := hw.1.1
    refine ⟨⟨z,hz,(hA z).mpr ⟨hzw,base _ hz⟩⟩,?_⟩
    intro k hk
    obtain ⟨kw,pk⟩ := (hA k).mp hk
    obtain ⟨l,hl,lw⟩ := hw.1.2 k kw
    exact ⟨l,hl,(hA l).mpr ⟨lw,step k kw pk l hl⟩⟩
  exact fun k hk => ((hA k).mp (hw.2 A h k hk)).2

theorem ZF.succ_le (Z : ZF M) (hw : Omega w) (h : Succ a b) :
    ∀ j, j ∈ₘ w → a ∈ₘ j → b = j ∨ b ∈ₘ j := by
  apply Z.omegaInd hw (fun j => a ∈ₘ j → b = j ∨ b ∈ₘ j)
  · by_formula
  · exact fun z hz e => (hz a e).elim
  · intro k _ ih l hl al
    rcases (hl a).mp al with ha|rfl
    · exact .inr ((hl b).mpr ((ih ha).symm))
    · exact .inl (Z.ext _ _ fun x => (h x).trans (hl x).symm)

theorem ZF.zero_le (Z : ZF M) (hw : Omega w) (h : EmptySet a) :
    ∀ j, j ∈ₘ w → a = j ∨ a ∈ₘ j := by
  apply Z.omegaInd hw (fun j => a = j ∨ a ∈ₘ j)
  · by_formula
  · exact fun _ hz => .inl (Z.emptyEq h hz)
  · exact fun _ _ ih _ hl => .inr ((hl a).mpr ih.symm)

theorem ZF.compareNat (Z : ZF M) (hw : Omega w) :
    ∀ i, i ∈ₘ w → ∀ j, j ∈ₘ w → i = j ∨ i ∈ₘ j ∨ j ∈ₘ i := by
  apply Z.omegaInd hw (fun i => ∀ j, j ∈ₘ w → i = j ∨ i ∈ₘ j ∨ j ∈ₘ i)
  · by_formula
  · exact fun _ h j hj => (Z.zero_le hw h j hj).imp_right Or.inl
  · intro k _ ih l hl j hj
    rcases ih j hj with e|e|e
    · exact .inr (.inr ((hl j).mpr (.inr e.symm)))
    · exact (Z.succ_le hw hl j hj e).imp_right Or.inl
    · exact .inr (.inr ((hl j).mpr (.inl e)))

def Fails (s x i : M) := ∃ A, At s i A ∧ ¬ x ∈ₘ A
def FirstFail (w s x i : M) :=
  i ∈ₘ w ∧ Fails s x i ∧ ∀ j, j ∈ₘ i → j ∈ₘ w → ¬ Fails s x j

theorem ZF.firstFail (Z : ZF M) (hw : Omega w) (x : M)
    (ex : ∃ i, i ∈ₘ w ∧ Fails s x i) : ∃! i, FirstFail w s x i := by
  have d : D (fun v : Fin 1 → M => Fails s x (v 0)) := by
    unfold Fails
    by_formula
  obtain ⟨A,hA⟩ := Z.sep w (Fails s x) d
  obtain ⟨k,hk⟩ := ex
  obtain ⟨i,hi,min⟩ := Z.regular A ⟨k,(hA k).mpr hk⟩
  obtain ⟨iw,fi⟩ := (hA i).mp hi
  refine ⟨i,⟨iw,fi,fun j hj jw fj => min j hj ((hA j).mpr ⟨jw,fj⟩)⟩,?_⟩
  rintro j ⟨jw,fj,mj⟩
  exact (Z.compareNat hw j jw i iw).resolve_right
    (fun e => e.elim (fun ji => min j ji ((hA j).mpr ⟨jw,fj⟩))
      (fun ij => mj i ij iw fi))

/-- The internal first-failure map is defined on a U-large set. Each
of its fibres is disjoint from an explicit member of U. -/
theorem incomplete_map (Z : ZF M) (hw : Omega w) (hu : UF Y U)
    (bad : ¬ Complete w Y U) :
    ∃ A g, A ∈ₘ U ∧ MapOn A w g ∧
      ∀ i, i ∈ₘ w → ∃ B, B ∈ₘ U ∧ ∀ x, At g x i → ¬ x ∈ₘ B := by
  unfold Complete at bad
  obtain ⟨s,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨hs,bad⟩ := Classical.not_imp.mp bad
  obtain ⟨b,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨hb,nb⟩ := Classical.not_imp.mp bad
  obtain ⟨A,hA⟩ := Z.hasDiff Y b
  have aU := (hu.diff (fun x hx => ((hb x).mp hx).1) hA).mpr nb
  have total : ∀ x, x ∈ₘ A → ∃! i, FirstFail w s x i := by
    intro x hx
    apply Z.firstFail hw
    obtain ⟨hy,hn⟩ := (hA x).mp hx
    by_contra no
    apply hn
    refine (hb x).mpr ⟨hy,?_⟩
    intro i B hi
    exact Classical.byContradiction fun h => no ⟨i,(Graph.pair hs hi).1,B,hi,h⟩
  have d : D (fun v : Fin 2 → M => FirstFail w s (v 0) (v 1)) := by
    unfold FirstFail Fails
    by_formula
  obtain ⟨g,hg,he⟩ := Z.formGraph A (FirstFail w s) (fun i => i ∈ₘ w)
    d total (fun _ _ _ hi => hi.1)
  refine ⟨A,g,aU,hg,?_⟩
  intro i hi
  obtain ⟨B,hB⟩ := Graph.get hs hi
  refine ⟨B,(Graph.pair hs hB).2,?_⟩
  intro x hx
  obtain ⟨B',hB',hn⟩ := ((he x (hg.pair hx).1 i).mp hx).2.1
  exact Graph.uniq hs hB' hB ▸ hn

end IU845
