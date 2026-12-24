import IUPrintedFieldcutFinalExactStock
import Mathlib.SetTheory.Cardinal.Regular

open Set Function MeasurableSpace TopologicalSpace MeasureTheory Ordinal
open scoped Classical Topology
namespace InvariantsUniversality.MarkedTable
open InvariantsUniversality.Transport.SimultaneousImprovement

noncomputable section
universe u

theorem hostCantor_Borel_surjection (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] :
    ∃ p : FairTape→Y,Measurable p ∧ Surjective p := by
  obtain ⟨f,mf,hf⟩ := measurable_injection_nat_bool_of_countablySeparated Y
  let e := mf.measurableEmbedding hf
  exact ⟨e.invFun,e.measurable_invFun,e.leftInverse_invFun.surjective⟩

abbrev HostBorelStage : Type 1 := ↥(Iio (ω₁ : Ordinal.{0}))
abbrev HostBorelRecipe := FairTape × (Bool × (ℕ→(ℕ×FairTape)))

def hostBorelRecipeDecode : FairTape→HostBorelRecipe :=
  (hostCantor_Borel_surjection HostBorelRecipe).choose

theorem hostBorelRecipeDecode_measurable : Measurable hostBorelRecipeDecode :=
  (hostCantor_Borel_surjection HostBorelRecipe).choose_spec.1

theorem hostBorelRecipeDecode_surjective : Surjective hostBorelRecipeDecode :=
  (hostCantor_Borel_surjection HostBorelRecipe).choose_spec.2

private theorem hostStage_enumerates (a : HostBorelStage) : ∃ f : ℕ→Option (Iio a.val),Surjective f := by
  let _ : Countable (Iio a.val) := (Cardinal.countable_Iio_of_lt_omega_one a.property).to_subtype
  exact exists_surjective_nat _

def hostStageEnum (a : HostBorelStage) : ℕ→Option (Iio a.val) :=
  (hostStage_enumerates a).choose

theorem hostStageEnum_surjective (a : HostBorelStage) : Surjective (hostStageEnum a) :=
  (hostStage_enumerates a).choose_spec

/-- A section is either a countable union of named base opens or
a countable union of complements of genuinely earlier sections. -/
def hostBorelCode {X : Type u} (base : ℕ→Set X) (a : HostBorelStage) (p : FairTape) (x : X) : Prop :=
  let q := hostBorelRecipeDecode p
  if q.2.1 then
    ∃ n : ℕ,∃ b : Iio a.val,hostStageEnum a (q.2.2 n).1=some b ∧
      ¬ hostBorelCode base ⟨b.val,(show b.val < a.val from b.property).trans (show a.val < ω₁ from a.property)⟩ (q.2.2 n).2 x
  else ∃ n : ℕ,q.1 n=true ∧ x∈base n
termination_by a.val
decreasing_by exact b.property

def hostBorelSection {X : Type u} (base : ℕ→Set X) (a : HostBorelStage) (p : FairTape) : Set X :=
  {x | hostBorelCode base a p x}

set_option maxHeartbeats 1300000 in
theorem hostBorelCode_measurable {X : Type u} [MeasurableSpace X] (base : ℕ→Set X)
    (mb : ∀ n,MeasurableSet (base n)) (a : HostBorelStage) :
    MeasurableSet {z : FairTape×X | hostBorelCode base a z.1 z.2} := by
  obtain ⟨a,ha⟩ := a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    let r : HostBorelStage := ⟨a,ha⟩
    let _ : Countable (Iio a) := (Cardinal.countable_Iio_of_lt_omega_one ha).to_subtype
    have mq : Measurable (fun z : FairTape×X=>hostBorelRecipeDecode z.1) :=
      hostBorelRecipeDecode_measurable.comp measurable_fst
    have mp (n : ℕ) : Measurable (fun z : FairTape×X=>(hostBorelRecipeDecode z.1).2.2 n) :=
      (measurable_pi_apply n).comp mq.snd.snd
    let left (z : FairTape×X) := ∃ n : ℕ, (hostBorelRecipeDecode z.1).1 n=true ∧ z.2∈base n
    let right (z : FairTape×X) := ∃ n : ℕ,∃ b : Iio a,
      hostStageEnum r ((hostBorelRecipeDecode z.1).2.2 n).1=some b ∧
      ¬ hostBorelCode base ⟨b.val,(show b.val < a from b.property).trans ha⟩ ((hostBorelRecipeDecode z.1).2.2 n).2 z.2
    have ml : Measurable left := Measurable.exists fun n=>
      (((measurable_pi_apply n).comp mq.fst).eq_const true).and (measurableSet_setOfPred.1 ((mb n).preimage measurable_snd))
    have mr : Measurable right := Measurable.exists fun n=>Measurable.exists fun b=>
      (((measurable_of_countable (fun j : ℕ=>hostStageEnum r j=some b)).comp (mp n).fst).and
        (measurableSet_setOfPred.1 ((ih b.val b.property ((show b.val < a from b.property).trans ha)).compl.preimage
          ((mp n).snd.prodMk measurable_snd))))
    have ms : Measurable (fun z : FairTape×X=>(hostBorelRecipeDecode z.1).2.1=true) := mq.snd.fst.eq_const true
    have e : {z : FairTape×X | hostBorelCode base ⟨a,ha⟩ z.1 z.2} =
        {z | ((hostBorelRecipeDecode z.1).2.1=true ∧ right z) ∨
          ((hostBorelRecipeDecode z.1).2.1≠true ∧ left z)} := by
      ext z
      change hostBorelCode base ⟨a,ha⟩ z.1 z.2 ↔ _
      rw [hostBorelCode]
      by_cases h : (hostBorelRecipeDecode z.1).2.1=true <;> simp [h,left,right,r]
    rw [e]
    exact ((ms.and mr).or (ms.not.and ml)).setOf

theorem hostBorelSection_measurable {X : Type u} [MeasurableSpace X] (base : ℕ→Set X)
    (mb : ∀ n,MeasurableSet (base n)) (a : HostBorelStage) (p : FairTape) :
    MeasurableSet (hostBorelSection base a p) :=
  (hostBorelCode_measurable base mb a).preimage (measurable_const.prodMk measurable_id)

theorem hostBorelSection_basic {X : Type u} (base : ℕ→Set X) (a : HostBorelStage) (I : Set ℕ) :
    ∃ p,hostBorelSection base a p=⋃ n∈I,base n := by
  obtain ⟨p,hp⟩ := hostBorelRecipeDecode_surjective
    ((fun n=>decide (n∈I)),false,fun _=>(0,fun _=>false))
  refine ⟨p,?_⟩
  ext x
  change hostBorelCode base a p x ↔ x∈⋃ n∈I,base n
  rw [hostBorelCode,hp]
  simp

theorem hostBorelSection_neg_union {X : Type u} (base : ℕ→Set X)
    (a : HostBorelStage) (b : ℕ→HostBorelStage) (hb : ∀ n,(b n).val<a.val)
    (p : ℕ→FairTape) :
    ∃ q,hostBorelSection base a q=⋃ n,(hostBorelSection base (b n) (p n))ᶜ := by
  let b' (n : ℕ) : Iio a.val := ⟨(b n).val,hb n⟩
  choose j hj using fun n=>hostStageEnum_surjective a (some (b' n))
  obtain ⟨q,hq⟩ := hostBorelRecipeDecode_surjective ((fun _=>false),true,fun n=>(j n,p n))
  refine ⟨q,?_⟩
  ext x
  change hostBorelCode base a q x ↔ x∈⋃ n,(hostBorelSection base (b n) (p n))ᶜ
  rw [hostBorelCode,hq]
  simp only [ite_true,mem_iUnion,mem_compl_iff]
  constructor
  · rintro ⟨n,i,hi,hn⟩
    have eq : i=b' n := Option.some.inj (hi.symm.trans (hj n))
    subst i
    exact ⟨n,hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,b' n,hj n,hn⟩

def hostBorelNext (a : HostBorelStage) : HostBorelStage :=
  ⟨Order.succ a.val,(Cardinal.isSuccLimit_omega 1).succ_lt a.property⟩

theorem hostBorelSection_compl {X : Type u} (base : ℕ→Set X) (a : HostBorelStage)
    (p : FairTape) :
    ∃ q,hostBorelSection base (hostBorelNext a) q=(hostBorelSection base a p)ᶜ := by
  obtain ⟨q,hq⟩ := hostBorelSection_neg_union base (hostBorelNext a) (fun _=>a)
    (fun _=>Order.lt_succ _) (fun _=>p)
  refine ⟨q,hq.trans ?_⟩
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨_,h⟩=>h,fun h=>⟨0,h⟩⟩

theorem hostBorelSections_cover_Borel {X : Type u} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (base : ℕ→Set X) (cover : ∀ U : Set X,IsOpen U→∃ I : Set ℕ,U=⋃ n∈I,base n)
    (S : Set X) (mS : MeasurableSet S) :
    ∃ (a : HostBorelStage) (p : FairTape),hostBorelSection base a p=S := by
  induction S,mS using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    obtain ⟨I,rfl⟩ := cover U hU
    let a : HostBorelStage := ⟨0,Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
    obtain ⟨p,eq⟩ := hostBorelSection_basic base a I
    exact ⟨a,p,eq⟩
  | compl U _ hU =>
    obtain ⟨a,p,rfl⟩ := hU
    obtain ⟨q,hq⟩ := hostBorelSection_compl base a p
    exact ⟨hostBorelNext a,q,hq⟩
  | iUnion f _ _ hf =>
    choose a p hp using hf
    choose q hq using fun n=>hostBorelSection_compl base (a n) (p n)
    let A : HostBorelStage := ⟨⨆ n, (hostBorelNext (hostBorelNext (a n))).val,
      Ordinal.iSup_lt_omega_one (fun n=>(hostBorelNext (hostBorelNext (a n))).property)⟩
    have ltA (n : ℕ) : (hostBorelNext (a n)).val<A.val :=
      (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun n=>(hostBorelNext (hostBorelNext (a n))).val) n)
    obtain ⟨P,hP⟩ := hostBorelSection_neg_union base A (fun n=>hostBorelNext (a n)) ltA q
    refine ⟨A,P,hP.trans ?_⟩
    ext x
    simp [hq,hp]

#print axioms hostBorelCode_measurable
#print axioms hostBorelSections_cover_Borel

end
end InvariantsUniversality.MarkedTable
