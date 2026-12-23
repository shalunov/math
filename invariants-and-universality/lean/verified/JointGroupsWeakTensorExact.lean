module
public import JointGroupsWeakWordPackExact

@[expose] public section
open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def formPostcomp {A D E : Type u} [AddCommGroup A] [AddCommGroup D] [AddCommGroup E]
    (f : D →+ E) (t : A →+ A →+ D) : A →+ A →+ E where
  toFun a := f.comp (t a)
  map_zero' := by ext x; simp
  map_add' := by intro a b; ext x; simp

def weakStageForm {b : Cardinal.{u}} (H : TableCode b.ord.ToType b)
    (tag : WordGlyph.{u} → b.ord.ToType) :
    TableAxisL (weakShadow H) →+ TableAxisR (weakShadow H) →+ SmallDivisible b := by
  classical
  exact formsOnCyclicSums Prod.snd Prod.snd (readWeakPalette H tag)

def weakReceivingForm {b : Cardinal.{u}} (H : TableCode b.ord.ToType b)
    (tag : WordGlyph.{u} → b.ord.ToType) :
    SequenceQuotient (TableAxisL (weakShadow H)) →+
      SequenceQuotient (TableAxisR (weakShadow H)) →+ SmallDivisible b :=
  retractedForm (fun _ => weakStageForm H tag)

def StageCyclicPresentation.weakDataTable {A : Type u} [AddCommGroup A] {a : Cardinal.{u}}
    {S : AdditiveStages A} (Q : StageCyclicPresentation A S a) (ha : ℵ₀ ≤ a)
    (t : A →+ A →+ SmallDivisible a) : TableCode a.ord.ToType a :=
  weakStageTable ha Q.small (fun n i j => t (Q.gen n i).val (Q.gen n j).val)

theorem weakReceivingForm_recovers {A : Type u} [AddCommGroup A]
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) {S : AdditiveStages A} (Q : StageCyclicPresentation A S a)
    (t : A →+ A →+ SmallDivisible a) (H : TableCode b.ord.ToType b)
    (h : WeakTableReceives (Q.weakDataTable ha t) H) :
    ∃ (tag : WordGlyph.{u} → b.ord.ToType) (E : a.ord.ToType ↪ b.ord.ToType)
      (l : A →+ SequenceQuotient (TableAxisL (weakShadow H)))
      (r : A →+ SequenceQuotient (TableAxisR (weakShadow H))),
      Function.Injective l ∧ Function.Injective r ∧
      ∀ x y, weakReceivingForm H tag (l x) (r y) = Finsupp.embDomain E (t x y) := by
  classical
  obtain ⟨tag,E,L,R,hL,hR,hv⟩ := weakStageTable_matching ha Q.small Q.ord _ H h
  let t' := formPostcomp (Finsupp.embDomain.addMonoidHom E) t
  let fL (n : ℕ) := cyclicReindex (L n) (m:=Prod.snd) (fun i => (hL n i).symm)
  let fR (n : ℕ) := cyclicReindex (R n) (m:=Prod.snd) (fun i => (hR n i).symm)
  let e (n : ℕ) := (fL n).comp (Q.iso n).symm.toAddMonoidHom
  let f (n : ℕ) := (fR n).comp (Q.iso n).symm.toAddMonoidHom
  have hbridge (n : ℕ) :
      formPullback (fL n) (fR n) (weakStageForm H tag) =
      formPullback ((S.level n).subtype.comp (Q.iso n).toAddMonoidHom)
        ((S.level n).subtype.comp (Q.iso n).toAddMonoidHom) t' := by
    apply cyclicSums_form_ext (Q.ord n) (Q.ord n)
    intro i j
    change weakStageForm H tag
      (fL n (DirectSum.of _ i (intCyclicOne (Q.ord n i))))
      (fR n (DirectSum.of _ j (intCyclicOne (Q.ord n j)))) =
        t' (Q.gen n i).val (Q.gen n j).val
    rw [show fL n = cyclicReindex (L n) (m:=Prod.snd) (fun i => (hL n i).symm) from rfl,
      cyclicReindex_one,show fR n = cyclicReindex (R n) (m:=Prod.snd) (fun i => (hR n i).symm) from rfl,
      cyclicReindex_one]
    unfold weakStageForm
    rw [formsOnCyclicSums_generator,hL,hR,hv]
    change clippedValue (Q.ord n i) (Q.ord n j) (t' (Q.gen n i).val (Q.gen n j).val) = _
    have h₁ : (Q.ord n i : ℤ) • t' (Q.gen n i).val (Q.gen n j).val = 0 := by
      have hh := congrArg Subtype.val (Q.gen_killed n i)
      change (Q.ord n i : ℤ) • (Q.gen n i).val = 0 at hh
      rw [← AddMonoidHom.zsmul_apply,← map_zsmul,hh,map_zero]
      rfl
    have h₂ : (Q.ord n j : ℤ) • t' (Q.gen n i).val (Q.gen n j).val = 0 := by
      have hh := congrArg Subtype.val (Q.gen_killed n j)
      change (Q.ord n j : ℤ) • (Q.gen n j).val = 0 at hh
      rw [← map_zsmul,hh,map_zero]
    simp [clippedValue,h₁,h₂]
  refine ⟨tag,E,S.seqEmbedding e,S.seqEmbedding f,
    S.seqEmbedding_injective e (fun n => (cyclicReindex_injective _ _).comp (Q.iso n).symm.injective),
    S.seqEmbedding_injective f (fun n => (cyclicReindex_injective _ _).comp (Q.iso n).symm.injective),?_⟩
  apply S.retractedForm_matches e f t' (fun _ => weakStageForm H tag)
  intro n x y
  have hh := congrArg (fun w => w ((Q.iso n).symm x) ((Q.iso n).symm y)) (hbridge n)
  change weakStageForm H tag (e n x) (f n y) =
    t' ((Q.iso n) ((Q.iso n).symm x)).val ((Q.iso n) ((Q.iso n).symm y)).val at hh
  simpa only [AddEquiv.apply_symm_apply] using hh

#print axioms weakReceivingForm_recovers
end
end IU.Root.Ch17.JointGroups
