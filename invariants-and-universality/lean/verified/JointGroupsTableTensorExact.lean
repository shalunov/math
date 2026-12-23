module
public import JointGroupsStageTableExact
public import JointGroupsCyclicReindexExact
public import JointGroupsCyclicSizeExact
public import JointGroupsStagedEmbeddingExact

@[expose] public section
open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure StageCyclicPresentation (A : Type u) [AddCommGroup A] (S : AdditiveStages A) (a : Cardinal.{u}) where
  I : ℕ → Type u
  small : ∀ n, Cardinal.mk (I n) ≤ a
  ord : ∀ n, I n → ℕ
  iso : ∀ n, (⨁ x, IntCyclic (ord n x)) ≃+ S.level n

namespace StageCyclicPresentation
variable {A D : Type u} [AddCommGroup A] [AddCommGroup D] {S : AdditiveStages A} {a : Cardinal.{u}}

def gen (Q : StageCyclicPresentation A S a) (n : ℕ) (i : Q.I n) : S.level n :=
  Q.iso n (DirectSum.of (fun i => IntCyclic (Q.ord n i)) i (intCyclicOne (Q.ord n i)))

theorem gen_killed (Q : StageCyclicPresentation A S a) (n : ℕ) (i : Q.I n) :
    (Q.ord n i : ℤ) • Q.gen n i = 0 := by
  unfold gen
  rw [← map_zsmul,← map_zsmul,intCyclicOne_annihilated,map_zero,map_zero]

def dataTable (Q : StageCyclicPresentation A S a) (ha : ℵ₀ ≤ a) (code : D → Bits)
    (t : A →+ A →+ D) : TableCode (ULift.{u} Bool) a :=
  stageBitTable ha Q.small code (fun n i j => t (Q.gen n i).val (Q.gen n j).val)
end StageCyclicPresentation

def formPullback {A B L R D : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup L] [AddCommGroup R] [AddCommGroup D]
    (e : A →+ L) (f : B →+ R) (T : L →+ R →+ D) : A →+ B →+ D where
  toFun x := (T (e x)).comp f
  map_zero' := by ext y; simp
  map_add' := by intro x z; ext y; simp

abbrev TableAxisL {b : Cardinal.{u}} (H : TableCode (ULift.{u} Bool) b) :=
  ⨁ i : TableLeft H, IntCyclic i.2
abbrev TableAxisR {b : Cardinal.{u}} (H : TableCode (ULift.{u} Bool) b) :=
  ⨁ i : TableRight H, IntCyclic i.2

def receiverStageForm {D : Type u} [AddCommGroup D] {b : Cardinal.{u}} (H : TableCode (ULift.{u} Bool) b)
    (read : Bits → D) : TableAxisL H →+ TableAxisR H →+ D := by
  classical
  exact formsOnCyclicSums Prod.snd Prod.snd (receiverPalette H read)

def tableReceivingForm {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] {b : Cardinal.{u}}
    (H : TableCode (ULift.{u} Bool) b) (read : Bits → D) :
    SequenceQuotient (TableAxisL H) →+ SequenceQuotient (TableAxisR H) →+ D :=
  retractedForm (fun _ => receiverStageForm H read)

theorem tableReceivingForm_recovers {A D : Type u} [AddCommGroup A] [AddCommGroup D] [DivisibleBy D ℤ]
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) {S : AdditiveStages A} (Q : StageCyclicPresentation A S a)
    (code : D → Bits) (read : Bits → D) (hcr : Function.LeftInverse read code)
    (t : A →+ A →+ D) (H : TableCode (ULift.{u} Bool) b)
    (h : TableReceives (Q.dataTable ha code t) H) :
    ∃ (l : A →+ SequenceQuotient (TableAxisL H)) (r : A →+ SequenceQuotient (TableAxisR H)),
      Function.Injective l ∧ Function.Injective r ∧
      ∀ x y, tableReceivingForm H read (l x) (r y) = t x y := by
  classical
  obtain ⟨L,R,hL,hR,hv⟩ := stageBitTable_matching ha Q.small code read hcr Q.ord _ H h
  let fL (n : ℕ) := cyclicReindex (L n) (m:=Prod.snd) (fun i => (hL n i).symm)
  let fR (n : ℕ) := cyclicReindex (R n) (m:=Prod.snd) (fun i => (hR n i).symm)
  let e (n : ℕ) := (fL n).comp (Q.iso n).symm.toAddMonoidHom
  let f (n : ℕ) := (fR n).comp (Q.iso n).symm.toAddMonoidHom
  have hbridge (n : ℕ) :
      formPullback (fL n) (fR n) (receiverStageForm H read) =
      formPullback ((S.level n).subtype.comp (Q.iso n).toAddMonoidHom)
        ((S.level n).subtype.comp (Q.iso n).toAddMonoidHom) t := by
    apply cyclicSums_form_ext (Q.ord n) (Q.ord n)
    intro i j
    change receiverStageForm H read
      (fL n (DirectSum.of _ i (intCyclicOne (Q.ord n i))))
      (fR n (DirectSum.of _ j (intCyclicOne (Q.ord n j)))) =
        t (Q.gen n i).val (Q.gen n j).val
    rw [show fL n = cyclicReindex (L n) (m:=Prod.snd) (fun i => (hL n i).symm) from rfl,cyclicReindex_one,
      show fR n = cyclicReindex (R n) (m:=Prod.snd) (fun i => (hR n i).symm) from rfl,cyclicReindex_one]
    unfold receiverStageForm
    rw [formsOnCyclicSums_generator,hL,hR,hv]
    have h₁ : (Q.ord n i : ℤ) • t (Q.gen n i).val (Q.gen n j).val = 0 := by
      have hh := congrArg Subtype.val (Q.gen_killed n i)
      change (Q.ord n i : ℤ) • (Q.gen n i).val = 0 at hh
      rw [← AddMonoidHom.zsmul_apply,← map_zsmul,hh,map_zero]
      rfl
    have h₂ : (Q.ord n j : ℤ) • t (Q.gen n i).val (Q.gen n j).val = 0 := by
      have hh := congrArg Subtype.val (Q.gen_killed n j)
      change (Q.ord n j : ℤ) • (Q.gen n j).val = 0 at hh
      rw [← map_zsmul,hh,map_zero]
    simp [clippedValue,h₁,h₂]
  refine ⟨S.seqEmbedding e,S.seqEmbedding f,
    S.seqEmbedding_injective e (fun n => (cyclicReindex_injective _ _).comp (Q.iso n).symm.injective),
    S.seqEmbedding_injective f (fun n => (cyclicReindex_injective _ _).comp (Q.iso n).symm.injective),?_⟩
  apply S.retractedForm_matches e f t (fun _ => receiverStageForm H read)
  intro n x y
  have hh := congrArg (fun w => w ((Q.iso n).symm x) ((Q.iso n).symm y)) (hbridge n)
  change receiverStageForm H read (e n x) (f n y) =
    t ((Q.iso n) ((Q.iso n).symm x)).val ((Q.iso n) ((Q.iso n).symm y)).val at hh
  simpa only [AddEquiv.apply_symm_apply] using hh

#print axioms tableReceivingForm_recovers
end
end IU.Root.Ch17.JointGroups
