import IUGregoryActualCollapseCommitmentRows

namespace InvariantsUniversality.GregoryCollapse
open Set Function EastonGround
open InvariantsUniversality.GregoryFragment
open scoped Classical
universe cwu

namespace CollapseCondition
variable {D : Type cwu}

structure LiteralWitnessName (D : Type cwu) where
  digit : ℕ→ℕ→PosetRO (CollapseCondition D)
  total : ∀ i, (⨆ k,digit i k)=⊤
  unique : ∀ i k l,k≠l→Disjoint (digit i k) (digit i l)

theorem literalWitness_decides_finite (W : LiteralWitnessName D) (n : ℕ)
    (p : CollapseCondition D) :
    ∃ q≤p,∃ w : Fin n→ℕ,∀ i,q∈roSet (W.digit i.val (w i)) := by
  induction n generalizing p with
  | zero =>
    exact ⟨p,le_rfl,Fin.elim0,fun i=>Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q,hq,w,read⟩ := ih p
    have hTop : q∈roSet (⨆ k,W.digit n k) := (W.total n).symm ▸ roSet_top q
    obtain ⟨r,hr,k,hR⟩ := (roSet_iSup_any _ _).mp hTop q le_rfl
    refine ⟨r,hr.trans hq,Fin.snoc w k,?_⟩
    intro i
    induction i using Fin.lastCases with
    | cast j =>
      rw [Fin.val_castSucc,Fin.snoc_castSucc]
      change r∈(W.digit j.val (w j) : LowerSet (CollapseCondition D))
      exact (W.digit j.val (w j) : LowerSet (CollapseCondition D)).lower hr (read j)
    | last => simpa only [Fin.val_last,Fin.snoc_last] using hR

def witnessProbe (g : D→Cantor) (W : LiteralWitnessName D) (b : ForbiddenCylinder) :
    PosetRO (CollapseCondition D) :=
  (⨅ i : Fin b.width,⨅ j : Fin b.width,
    if b.bits i j then groundBitEvent g i.val j.val else (groundBitEvent g i.val j.val)ᶜ)⊓
    (⨅ i : Fin b.width,W.digit i.val (b.digits i))

theorem commitmentTape_of_literalWitnessName {g : D→Cantor} {F : Set ForbiddenCylinder}
    (W : LiteralWitnessName D) (safe : ∀ b∈F,witnessProbe g W b=⊥) :
    Nonempty (CommitmentTape g F) := by
  let asks (n : ℕ) (s : Fin n→D) (w : List ℕ) : Prop :=
    ∀ h : Injective s,∀ i : Fin w.length,
      (⟨n,s,h⟩ : CollapseCondition D)∈roSet (W.digit i.val w[i.val])
  refine ⟨{ asks:=asks,persist:=?_,agree:=?_,dense:=?_,avoids:=?_ }⟩
  · intro m n h s w hS hw e i
    have hI : Injective (s∘Fin.castLE h) := hS.comp (Fin.castLE_injective h)
    have le : (⟨n,s,e⟩ : CollapseCondition D)≤⟨m,s∘Fin.castLE h,hI⟩ :=
      ⟨h,fun _=>rfl⟩
    exact (W.digit i.val w[i.val] : LowerSet (CollapseCondition D)).lower le (hw hI i)
  · intro n s w v hi hw hv i iw iv
    let p : CollapseCondition D := ⟨n,s,hi⟩
    have hW : p∈roSet (W.digit i w[i]) := hw hi ⟨i,iw⟩
    have hV : p∈roSet (W.digit i v[i]) := hv hi ⟨i,iv⟩
    by_contra e
    have hB := (disjoint_iff.mp (W.unique i _ _ e))
    exact roSet_bot p (hB ▸ (roSet_inf _ _ p).mpr ⟨hW,hV⟩)
  · intro m s hs k
    obtain ⟨q,hq,w,read⟩ := literalWitness_decides_finite W k ⟨m,s,hs⟩
    obtain ⟨le,old⟩ := hq
    refine ⟨q.width,le,q.read,List.ofFn w,q.faithful,funext old,by simp,?_⟩
    intro hi i
    have e : i.val<k := by
      simpa only [List.length_ofFn] using i.isLt
    simpa only [List.getElem_ofFn] using read ⟨i.val,e⟩
  · intro n s w hi hw b hb hn hLen both
    let p : CollapseCondition D := ⟨n,s,hi⟩
    have hBits : p∈roSet (⨅ i : Fin b.width,⨅ j : Fin b.width,
        if b.bits i j then groundBitEvent g i.val j.val else (groundBitEvent g i.val j.val)ᶜ) := by
      apply (collapseRoSet_iInfAny _ p).mpr
      intro i
      apply (collapseRoSet_iInfAny _ p).mpr
      intro j
      exact (groundSignedBit_exact_of_old g (i.isLt.trans_le hn) (b.bits i j)).mpr (both.1 i j)
    have hDigits : p∈roSet (⨅ i : Fin b.width,W.digit i.val (b.digits i)) := by
      apply (collapseRoSet_iInfAny _ p).mpr
      intro i
      have hh : p∈roSet (W.digit i.val (w[i.val]'(i.isLt.trans_le hLen))) :=
        hw hi ⟨i.val,i.isLt.trans_le hLen⟩
      rw [both.2 i] at hh
      exact hh
    exact roSet_bot p (safe b hb ▸ (roSet_inf _ _ p).mpr ⟨hBits,hDigits⟩)

/-- The local actual commitment tape yields a genuine literal
Boolean digit name for a witness in the original forbidden bank. -/
theorem literalWitnessName_of_commitmentTape [Infinite D] {g : D→Cantor} {F : Set ForbiddenCylinder}
    (C : CommitmentTape g F) :
    ∃ W : LiteralWitnessName D,∀ b∈F,witnessProbe g W b=⊥ := by
  let W : LiteralWitnessName D :=
    ⟨witnessDigitEvent C,(fun i=>(witnessDigitEvent_partition C i).1),
      fun i=>(witnessDigitEvent_partition C i).2⟩
  exact ⟨W,fun b hb=>forbiddenBooleanProbe_eq_bot C hb⟩

theorem literalWitnessName_iff_commitmentTape [Infinite D] {g : D→Cantor} {F : Set ForbiddenCylinder} :
    (∃ W : LiteralWitnessName D,∀ b∈F,witnessProbe g W b=⊥) ↔ Nonempty (CommitmentTape g F) :=
  ⟨fun ⟨W,hW⟩=>commitmentTape_of_literalWitnessName W hW,
    fun ⟨C⟩=>literalWitnessName_of_commitmentTape C⟩

end CollapseCondition

#print axioms CollapseCondition.commitmentTape_of_literalWitnessName
#print axioms CollapseCondition.literalWitnessName_iff_commitmentTape
end InvariantsUniversality.GregoryCollapse
