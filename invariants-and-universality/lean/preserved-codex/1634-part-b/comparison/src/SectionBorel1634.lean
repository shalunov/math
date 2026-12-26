import ProductPower1634
import Borel1634

/-! Reading countable parameters of a Borel test over a product of a
countably closed poset and a ccc poset. A section is valid below the
chosen left condition, uniformly over all further left refinements.
This last clause is essential for negation and countable unions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal Order Set IU1631 IU1632 EastonGround
universe u v
variable {P Q : Type u} [Preorder P] [Preorder Q]

def Section (p : P) (a : PosetRO (P × Q)) (b : PosetRO Q) : Prop :=
  ∀ t ≤ p, ∀ q : Q, (t,q) ∈ roSet a ↔ q ∈ roSet b

namespace Section
variable {a c : PosetRO (P × Q)} {b d : PosetRO Q} {p t : P} {q : Q}

theorem of_le (h : Section p a b) (ht : t ≤ p) : Section t a b :=
  fun r hr => h r (hr.trans ht)

theorem down (h : Section p a b) (ha : condition (p,q) ≤ a) : condition q ≤ b :=
  (condition_le_iff _ _).mpr ((h p le_rfl q).mp ((condition_le_iff _ _).mp ha))

theorem lifted (p : P) (b : PosetRO Q) : Section p (rightLift P b) b :=
  fun _ _ _ => Iff.rfl

theorem inf (h : Section p a b) (h' : Section p c d) : Section p (a ⊓ c) (b ⊓ d) :=
  fun t ht q => and_congr (h t ht q) (h' t ht q)

theorem compl (h : Section p a b) : Section p aᶜ bᶜ := by
  intro t ht q
  change (t,q) ∈ (a.valᶜ : LowerSet (P × Q)) ↔ q ∈ (b.valᶜ : LowerSet Q)
  rw [lower_mem_hnot,lower_mem_hnot]
  exact ⟨fun hn s hs hm => hn (t,s) ⟨le_rfl,hs⟩ ((h t ht s).mpr hm),
    fun hn r hr hm => hn r.2 hr.2 ((h r.1 (hr.1.trans ht) r.2).mp hm)⟩

theorem sup (h : Section p a b) (h' : Section p c d) : Section p (a ⊔ c) (b ⊔ d) := by
  simpa only [compl_inf,compl_compl] using (h.compl.inf h'.compl).compl

theorem imp (h : Section p a b) (h' : Section p c d) : Section p (a ⇨ c) (b ⇨ d) := by
  rw [himp_eq,himp_eq]
  exact h'.sup h.compl

theorem equiv (h : Section p a b) (h' : Section p c d) : Section p (same a c) (same b d) :=
  (h.imp h').inf (h'.imp h)

theorem join {I : Type v} {A : I → PosetRO (P × Q)} {B : I → PosetRO Q}
    (h : ∀ i, Section p (A i) (B i)) : Section p (⨆ i, A i) (⨆ i, B i) := by
  intro t ht q
  rw [roSet_iSup_any,roSet_iSup_any]
  constructor
  · intro ha r hr
    obtain ⟨s,hs,i,hi⟩ := ha (t,r) ⟨le_rfl,hr⟩
    exact ⟨s.2,hs.2,i,(h i s.1 (hs.1.trans ht) s.2).mp hi⟩
  · intro hb r hr
    obtain ⟨s,hs,i,hi⟩ := hb r.2 hr.2
    exact ⟨(r.1,s),⟨le_rfl,hs⟩,i,(h i r.1 (hr.1.trans ht) s).mpr hi⟩

theorem meet {I : Type v} {A : I → PosetRO (P × Q)} {B : I → PosetRO Q}
    (h : ∀ i, Section p (A i) (B i)) : Section p (⨅ i, A i) (⨅ i, B i) := by
  simpa only [compl_iSup,compl_compl] using (join fun i => (h i).compl).compl

end Section

/-- The local real-name theorem also applies to the entries of a code
and to all its node values, with any countable indexing type. -/
theorem local_section [Nonempty P] [Nonempty Q]
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hQ : DeltaCount.ChainCondition (succ ℵ₀) (@SparseNames.Compatible Q _))
    {I : Type} [Countable I] (f : I → PosetRO (P × Q)) (base : P) :
    ∃ p ≤ base, ∃ g : I → PosetRO Q, ∀ i, Section p (f i) (g i) := by
  have hI : #(ULift.{u} I) ≤ #(Color (ℵ₀ : Cardinal.{u})) :=
    (mk_le_aleph0_iff.mpr inferInstance).trans_eq (mk_ord_toType _).symm
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hI
  let u : I → Color (ℵ₀ : Cardinal.{u}) := fun i => e ⟨i⟩
  have hu : Function.Injective u := fun _ _ h => congrArg ULift.down (e.injective h)
  let v := Function.extend u f (fun _ => ⊥)
  obtain ⟨p,hp,g,hg⟩ := productRealLocal hP hQ v base
  rw [bitsName_eq] at hg
  refine ⟨p,hp,g ∘ u,?_⟩
  intro i t ht q
  have hfix : condition (t,q) ≤ leftLift Q (condition p) :=
    (condition_le_iff _ _).mpr ((condition_le_iff t (condition p)).mp (condition_mono ht))
  have hs := (hfix.trans hg).trans (iInf_le _ (u i))
  simp only [v,hu.extend_apply,Function.comp_apply] at hs
  constructor
  · intro hm
    exact (condition_le_iff (t,q) (rightLift P (g (u i)))).mp
      ((le_inf le_rfl ((condition_le_iff _ _).mpr hm)).trans (le_himp_iff.mp (hs.trans inf_le_left)))
  · intro hm
    have hq : condition (t,q) ≤ rightLift P (g (u i)) := (condition_le_iff _ _).mpr hm
    exact (condition_le_iff _ _).mp
      ((le_inf le_rfl hq).trans (le_himp_iff.mp (hs.trans inf_le_right)))

end IU1634.Borel
