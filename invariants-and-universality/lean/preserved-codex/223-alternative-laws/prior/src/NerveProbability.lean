import NerveSamples

/-! Literal fair probabilities via internal Borel covers. A sandwich and
Borel reflection under finite flips suffice to transfer the ordinary
zero-one theorem. The hypotheses below are separate from the outcome. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}
open IU1082 (Code)
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (finite_flip_zero_one)
open Set MeasureTheory Filter
open scoped ENNReal Classical

def mass (p : R M → Prop) : ℝ≥0∞ :=
  sInf {t | ∃ c : Code, c.raw ∈ M ∧ (∀ x : R M, p x → x.val ∈ c.denote) ∧ t = fairHaar c.denote}

def Tail (x y : Tape) := ∃ n : ℕ, ∀ i ≥ n, x i = y i
def Stable (p : R M → Prop) := ∀ x y : R M, Tail x.val y.val → (p x ↔ p y)
def masks := {g : Tape | ∃ n : ℕ, ∀ i ≥ n, g i = false}

structure BorelAccuracy (Z : TransitiveZF M) : Prop where
  sandwich : ∀ p, D (Re Z) p → ∃ c d : Code, c.raw ∈ M ∧ d.raw ∈ M ∧
    fairHaar c.denote = fairHaar d.denote ∧
    (∀ x : R M, x.val ∈ c.denote → p x) ∧ (∀ x : R M, p x → x.val ∈ d.denote)
  reflection : ∀ c d : Code, c.raw ∈ M → d.raw ∈ M → ∀ g ∈ masks,
    (∀ x y : R M, rawXor g x.val = y.val → x.val ∈ c.denote → y.val ∈ d.denote) →
      ∀ᵐ x ∂fairHaar, x ∈ c.denote → rawXor g x ∈ d.denote

theorem mask_count : masks.Countable := by
  apply (actualDegree_fibres_countable (actualDegree (fun _ => false))).mono
  intro g hg
  have h := actual_degree_finite_flip (fun _ => false) g hg
  have e : rawXor g (fun _ => false) = g := by
    funext i
    simp [rawXor]
  rw [e] at h
  exact h

theorem mask_mul {a b : Tape} (ha : a ∈ masks) (hb : b ∈ masks) :
    rawXor a b ∈ masks := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨k,hk⟩ := hb
  exact ⟨max n k, fun i hi => by simp [rawXor,hn i (by omega),hk i (by omega)]⟩

theorem zero_mask : (fun _ => false) ∈ masks := ⟨0,fun _ _ => rfl⟩

theorem xor_assoc (a b x : Tape) :
    rawXor a (rawXor b x) = rawXor (rawXor a b) x := by
  funext i
  unfold rawXor
  cases a i <;> cases b i <;> simp

theorem flip_tail (x : Tape) {g : Tape} (hg : g ∈ masks) : Tail x (rawXor g x) := by
  obtain ⟨n,h⟩ := hg
  exact ⟨n,fun i hi => by simp [rawXor,h i hi]⟩

variable {p q : R M → Prop} (A₀ : BorelAccuracy Z)
include A₀

theorem mass_zero_one (d : D (Re Z) p) (s : Stable p) :
    (mass p = 0 ∧ Full (fun x => ¬ p x)) ∨ (mass p = 1 ∧ Full p) := by
  obtain ⟨c,b,hc,hb,eq,l,u⟩ := A₀.sandwich p d
  have em : mass p = fairHaar b.denote := by
    refine le_antisymm (sInf_le ⟨b,hb,u,rfl⟩) (le_sInf ?_)
    rintro _ ⟨t,ht,r,rfl⟩
    rw [← eq]
    apply measure_mono_ae
    have e := A₀.reflection c t hc ht _ zero_mask
      (fun x y h hx => r y (by rw [← show x = y from Subtype.ext h]; exact l x hx))
    exact e
  let T := ⋂ g ∈ masks, rawXor g ⁻¹' b.denote
  have m : MeasurableSet T := MeasurableSet.biInter mask_count
    fun g _ => b.measurable.preimage (rawXor_translate_cont g).measurable
  have E : fairHaar T = fairHaar b.denote := by
    refine le_antisymm (measure_mono fun x hx => mem_iInter₂.mp hx _ zero_mask) ?_
    rw [← eq]
    apply measure_mono_ae
    have h : ∀ᵐ x ∂fairHaar, ∀ g ∈ masks, x ∈ c.denote → rawXor g x ∈ b.denote := by
      apply (ae_ball_iff mask_count).mpr
      intro g hg
      apply A₀.reflection c b hc hb g hg
      intro x y e t
      exact u y ((s x y (e ▸ flip_tail x.val hg)).mp (l x t))
    exact h.mono fun _ hx h' => mem_iInter₂.mpr fun g hg => hx g hg h'
  have inv : ∀ g ∈ masks, rawXor g ⁻¹' T = T := by
    intro g hg
    have imp (x : Tape) (hx : x ∈ T) : rawXor g x ∈ T := by
      apply mem_iInter₂.mpr
      intro t ht
      change rawXor t (rawXor g x) ∈ b.denote
      rw [xor_assoc]
      exact mem_iInter₂.mp hx _ (mask_mul ht hg)
    ext x
    exact ⟨fun h => rawXor_add_cancel g x ▸ imp (rawXor g x) h,imp x⟩
  rcases finite_flip_zero_one T m.nullMeasurableSet inv with h|h
  · rw [E] at h
    exact .inl ⟨em.trans h,b,hb,h,fun x hx v => hx (u x v)⟩
  · rw [E] at h
    have one := eq.trans h
    have z : fairHaar c.denoteᶜ = 0 := by rw [measure_compl c.measurable (measure_ne_top _ _),one,measure_univ,tsub_self]
    exact .inr ⟨em.trans h,c.neg,code_neg Z hc,z,fun x hx => l x (not_not.mp hx)⟩

theorem positive_iff (H : FairRules Z) (d : D (Re Z) p) (s : Stable p) :
    Positive p ↔ 0 < mass p := by
  rcases mass_zero_one A₀ d s with ⟨e,h⟩|⟨e,h⟩
  · rw [e]
    exact iff_of_false (fun t => t h) (lt_irrefl _)
  · rw [e]
    exact iff_of_true (positive_of_full H h) zero_lt_one

theorem full_iff (H : FairRules Z) (d : D (Re Z) p) (s : Stable p) :
    Full p ↔ mass p = 1 := by
  rcases mass_zero_one A₀ d s with ⟨e,h⟩|⟨e,h⟩
  · exact iff_of_false (fun t => positive_of_full H t h) (fun t => zero_ne_one (e.symm.trans t))
  · exact iff_of_true h e

theorem equal_mass (H : FairRules Z) (d : D (Re Z) p) (s : Stable p)
    (d' : D (Re Z) q) (s' : Stable q) :
    mass p = mass q ↔ (Full p ↔ Full q) := by
  rw [full_iff A₀ H d s,full_iff A₀ H d' s']
  rcases mass_zero_one A₀ d s with ⟨t,_⟩|⟨t,_⟩ <;>
    rcases mass_zero_one A₀ d' s' with ⟨v,_⟩|⟨v,_⟩ <;> simp [t,v]

end IU223
