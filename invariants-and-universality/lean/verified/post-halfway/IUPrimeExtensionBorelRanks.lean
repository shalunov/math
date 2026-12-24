import IUPrimeExtensionOuterRealizer
import Mathlib.SetTheory.Cardinal.Regular

open Set Function MeasureTheory Ordinal Order
open scoped Classical
namespace InvariantsUniversality.PrimeExtension

/-- Boldface additive rank, indexed at the actual positive Borel rank.
At rank 1 the union constructor is impossible. At every higher countable
rank it uses complements of sections of strictly smaller positive rank. -/
inductive PrimeSigma {X : Type*} [TopologicalSpace X] : Ordinal.{0} → Set X → Prop
  | openSet (a : Ordinal.{0}) (S : Set X) : IsOpen S → PrimeSigma a S
  | countableUnion (a : Ordinal.{0}) (b : ℕ → Ordinal.{0}) (S : ℕ → Set X) :
    (∀ i,1≤b i) → (∀ i,b i<a) → (∀ i,PrimeSigma (b i) (S i)) →
      PrimeSigma a (⋃ i,(S i)ᶜ)

def PrimePi {X : Type*} [TopologicalSpace X] (a : Ordinal.{0}) (S : Set X) : Prop :=
  PrimeSigma a Sᶜ

namespace PrimeSigma

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem mono {a b : Ordinal.{0}} {S : Set X} (h : PrimeSigma a S) (le : a≤b) :
    PrimeSigma b S := by
  cases h with
  | openSet _ _ ho => exact openSet b _ ho
  | countableUnion _ c T hc hlt hT =>
    exact countableUnion b c T hc (fun i=>(hlt i).trans_le le) hT

theorem preimage {b : Ordinal.{0}} {S : Set Y} (h : PrimeSigma b S) {f : X→Y}
    (hf : Continuous f) : PrimeSigma b (f ⁻¹' S) := by
  induction h with
  | openSet b S ho => exact openSet b _ (ho.preimage hf)
  | countableUnion b c T hc hlt hT ih =>
    have q := countableUnion b c (fun i=>f ⁻¹' T i) hc hlt ih
    simpa only [preimage_iUnion,preimage_compl] using q

theorem measurableSet [MeasurableSpace X] [OpensMeasurableSpace X] {a : Ordinal.{0}}
    {S : Set X} (h : PrimeSigma a S) : MeasurableSet S := by
  induction h with
  | openSet _ _ ho => exact ho.measurableSet
  | countableUnion _ _ _ _ _ _ ih => exact MeasurableSet.iUnion (fun n=>(ih n).compl)

theorem rankOne {S : Set X} : PrimeSigma 1 S ↔ IsOpen S := by
  constructor
  · intro h
    cases h with
    | openSet _ _ ho => exact ho
    | countableUnion _ _ _ h₁ h₂ _ => exact (not_lt_of_ge (h₁ 0) (h₂ 0)).elim
  · exact openSet 1 S

theorem complement_succ {a : Ordinal.{0}} {S : Set X} (h₁ : 1≤a) (h : PrimeSigma a S) :
    PrimeSigma (Order.succ a) Sᶜ := by
  have q := countableUnion (Order.succ a) (fun _=>a) (fun _=>S) (fun _=>h₁)
    (fun _=>Order.lt_succ a) (fun _=>h)
  simpa only [iUnion_const] using q

theorem allBorel [MeasurableSpace X] [BorelSpace X] {S : Set X} (h : MeasurableSet S) :
    ∃ a : Ordinal.{0},1≤a ∧ a<ω₁ ∧ PrimeSigma a S := by
  induction S,h using MeasurableSet.induction_on_open with
  | isOpen S h => exact ⟨1,le_rfl,(Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one),openSet 1 S h⟩
  | compl S _ ih =>
    obtain ⟨a,ha,hb,hc⟩ := ih
    exact ⟨Order.succ a,ha.trans (Order.le_succ a),(Cardinal.isSuccLimit_omega 1).succ_lt hb,
      complement_succ ha hc⟩
  | iUnion S _ _ ih =>
    choose a ha hb hc using ih
    let b (i : ℕ) := Order.succ (a i)
    let q : Ordinal.{0} := ⨆ i,Order.succ (b i)
    have hb' (i : ℕ) : 1≤b i := (ha i).trans (Order.le_succ _)
    have hlt (i : ℕ) : b i<q := (Order.lt_succ _).trans_le (Ordinal.le_iSup
      (fun i=>Order.succ (b i)) i)
    have bcnt (i : ℕ) : b i<ω₁ := (Cardinal.isSuccLimit_omega 1).succ_lt (hb i)
    have qcnt : q<ω₁ := Ordinal.iSup_lt_omega_one
      (fun i=>(Cardinal.isSuccLimit_omega 1).succ_lt (bcnt i))
    refine ⟨q,(hb' 0).trans (hlt 0).le,qcnt,?_⟩
    have z := countableUnion q b (fun i=>(S i)ᶜ) hb' hlt
      (fun i=>complement_succ (ha i) (hc i))
    simpa only [compl_compl] using z

end PrimeSigma

namespace PrimePi

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem preimage {b : Ordinal.{0}} {S : Set Y} (h : PrimePi b S) {f : X→Y}
    (hf : Continuous f) : PrimePi b (f ⁻¹' S) := by
  change PrimeSigma b (f ⁻¹' S)ᶜ
  rw [← preimage_compl]
  exact PrimeSigma.preimage h hf

theorem mono {a b : Ordinal.{0}} {S : Set X} (h : PrimePi a S) (le : a≤b) :
    PrimePi b S := PrimeSigma.mono h le

theorem measurableSet [MeasurableSpace X] [OpensMeasurableSpace X]
    {a : Ordinal.{0}} {S : Set X} (h : PrimePi a S) : MeasurableSet S :=
  (PrimeSigma.measurableSet h).of_compl

theorem rankOne {S : Set X} : PrimePi 1 S ↔ IsClosed S := by
  change PrimeSigma 1 Sᶜ ↔ IsClosed S
  rw [PrimeSigma.rankOne,isOpen_compl_iff]

theorem allBorel [MeasurableSpace X] [BorelSpace X] {S : Set X} (h : MeasurableSet S) :
    ∃ a : Ordinal.{0},1≤a ∧ a<ω₁ ∧ PrimePi a S := PrimeSigma.allBorel h.compl

end PrimePi

end InvariantsUniversality.PrimeExtension
