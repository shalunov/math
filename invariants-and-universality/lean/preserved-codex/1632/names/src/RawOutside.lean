import RawCodes

/-! The extension at line 3207 as one W-name. Mix the input itself with
the coded singleton so the original set, including any irrelevant entries,
is unchanged in Boolean equality below p. -/
noncomputable section
namespace IU1632.Raw
open EastonBV EastonBV.Name FirstOrder FirstOrder.Language
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p c : B}

private theorem push {x y z : Name B} (h : c ≤ beq x y) (hz : c ≤ mem z x) :
    c ≤ mem z y := by
  rw [beq_iff] at h
  exact (le_inf le_rfl hz).trans (mem_congr_set (h.trans inf_le_left))

/-- All entries of the field graph on one Boolean region. -/
def Branch (c : B) (s : Name B) (S : Components L B) : Prop :=
  c ≤ reads (Keys L) s ∧ ∀ k, c ≤ beq (read s k) (S.field k)

theorem Branch.of_eq {s t : Name B} {S : Components L B}
    (h : c ≤ beq s t) (ht : Branch c t S) : Branch c s S := by
  have hr := ht.1
  rw [← reads_code] at hr
  have hs : c ≤ reads (Keys L) s := by
    rw [← reads_code]
    refine le_iInf fun i => ?_
    have eq := SetFormula.eval_context keyCode c (fixed2 (check (label i)) t)
      (fixed2 (check (label i)) s) (by
        intro k
        cases k using Fin.cases with
        | zero => exact same
        | succ k =>
          cases k using Fin.cases with
          | zero => exact flip h
          | succ k => exact Fin.elim0 k)
    exact (cuts eq le_rfl).mp (hr.trans (iInf_le _ i))
  exact ⟨hs, fun i =>
    chain (read_unique ht.1 i _ (push h (read_at hs i))) (ht.2 i)⟩

theorem Branch.valid {s : Name B} {S : Components L B}
    (h : Branch c s S) (v : c ≤ S.lawful) : c ≤ (decode L s).lawful := by
  have ha : c ≤ beq (decode L s).A S.A := h.2 none
  refine le_iInf fun n => le_iInf fun f => le_iInf fun x => le_himp_iff.mpr ?_
  let d := c ⊓ ⨅ i, mem (x i) (decode L s).A
  have hd : d ≤ c := inf_le_left
  have hx : d ≤ ⨅ i, mem (x i) S.A :=
    le_iInf fun i => push (hd.trans ha) (inf_le_right.trans (iInf_le _ i))
  have hf : c ≤ beq ((decode L s).functions f) (S.functions f) := h.2 (some (.inl ⟨n,f⟩))
  have eq := SetFormula.eval_context outputCode d
    (SetFormula.fixed3 S.A (tuple x) (S.functions f))
    (SetFormula.fixed3 (decode L s).A (tuple x) ((decode L s).functions f)) (by
      intro i
      cases i using Fin.cases with
      | zero => exact hd.trans (flip ha)
      | succ i =>
        cases i using Fin.cases with
        | zero => exact same
        | succ i =>
          cases i using Fin.cases with
          | zero => exact hd.trans (flip hf)
          | succ i => exact Fin.elim0 i)
  rw [outputCode_read, outputCode_read] at eq
  have hv := ((v.trans (iInf_le _ n)).trans (iInf_le _ f)).trans (iInf_le _ x)
  exact (cuts eq le_rfl).mp ((le_inf hd hx).trans (le_himp_iff.mp hv))

def onePoint (L : Language.{u,u}) (B : Type u) [CompleteBooleanAlgebra B] :
    Components L B where
  A := insertTop empty empty
  relations := fun _ => empty
  functions := fun {n} _ =>
    insertTop (pair (tuple (n := n) fun _ => empty) empty) empty

theorem onePoint_lawful (L : Language.{u,u}) :
    c ≤ (onePoint L B).lawful := by
  refine le_iInf fun n => le_iInf fun f => le_iInf fun x => le_himp_iff.mpr ?_
  simp only [onePoint, Components.graph, mem_singleton_read]
  refine le_inf (le_iSup_of_le empty (le_inf same (pair_congr
    (tuple_congr _ _ fun i => inf_le_right.trans (iInf_le _ i)) same))) ?_
  exact le_iInf fun y => le_iInf fun z => le_himp_iff.mpr
    (chain (inf_le_right.trans (inf_le_left.trans inf_le_left))
      (flip (inf_le_right.trans (inf_le_right.trans inf_le_left))))

theorem outside {s : Name B} (hs : p ≤ reads (Keys L) s) :
    ∃ t, p ≤ beq t s ∧ Branch p t (decode L s) ∧ Branch pᶜ t (onePoint L B) := by
  let a : ULift.{u} Bool → B := fun i => if i.down then p else pᶜ
  let r := namedFamilyGraph label (onePoint L B).field
  let z : ULift.{u} Bool → Name B := fun i => if i.down then s else r
  have dis : ∀ i j, i ≠ j → Disjoint (a i) (a j) := by
    rintro ⟨i⟩ ⟨j⟩ h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (h rfl).elim
  have h₁ : p ≤ beq (mix a z) s := mix_at a z dis ⟨true⟩
  have h₂ : pᶜ ≤ beq (mix a z) r := mix_at a z dis ⟨false⟩
  have hg := family_graph (onePoint L B).field
  refine ⟨_,h₁,Branch.of_eq h₁ ⟨hs,?_⟩,Branch.of_eq h₂ ⟨le_top.trans hg.1.ge,
    fun i => le_top.trans (hg.2 i).ge⟩⟩
  rintro (_ | (⟨n,f⟩ | ⟨n,r⟩)) <;> exact same

end IU1632.Raw

#print axioms IU1632.Raw.Branch.of_eq
#print axioms IU1632.Raw.Branch.valid
#print axioms IU1632.Raw.onePoint_lawful
#print axioms IU1632.Raw.outside
