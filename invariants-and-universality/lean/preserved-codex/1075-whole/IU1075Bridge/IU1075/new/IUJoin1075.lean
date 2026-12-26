import IUReads1075
import IUUntwist1075
import IUTarget1075
import IUWeak1075

/-! The precise diagonal intertwining problem and its downstream consequence.
No hypothesis here supplies a homomorphism, transfer or hyperfinite exhaustion. -/
namespace IU1075.Source
open MeasureTheory MulAction Set InvariantsUniversality.JPCube
open IUPostPopa (D₀ Above)
open scoped ENNReal

variable {Q G X : Type} [Group Q] [Countable Q] [Group G] [Countable G]
  [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]

/-- Remaining rigidity problem on the literal normal copy of SL₃(ℤ). -/
def Intertwines (r : Cantor) (F : Subgroup Q) (c : Λ r → Ω r → D₀ F) :=
  ∃ J : Ω r × Ω r → D₀ F, Measurable[inferInstance, ⊤] J ∧
    ∀ k : normalSL r, ∀ᵐ p ∂(law r).prod (law r),
      J (k.val • p.1,k.val • p.2) = c k.val p.1 * J p * (c k.val p.2)⁻¹

theorem common_domain (r : Cantor) (F : Subgroup Q)
    (c : Λ r → Ω r → D₀ F) (mc : ∀ g, Measurable[inferInstance, ⊤] (c g))
    (cc : ∀ g h x, c (g*h) x = c g (h • x) * c h x)
    (U : Set (Ω r)) (mU : MeasurableSet U) (hU : ∀ᵐ x ∂law r, x ∈ U)
    (invU : ∀ g : Λ r, ∀ x ∈ U, g • x ∈ U)
    (ij : Intertwines r F c) :
    ∃ (S : Set (Ω r)) (t : Ω r → D₀ F) (ρ : Λ r →* D₀ F),
      S ⊆ U ∧ MeasurableSet S ∧ (∀ᵐ x ∂law r, x ∈ S) ∧
      (∀ g : Λ r, ∀ x : S, g • x.val ∈ S) ∧
      (∀ x ∈ S, ∀ g : Λ r, g • x = x → g = 1) ∧
      Measurable[inferInstance, ⊤] t ∧
      ∀ g, ∀ x ∈ S, c g x = t (g • x) * ρ g * (t x)⁻¹ := by
  let _ : MeasurableSpace (D₀ F) := ⊤
  have : Countable (D₀ F) :=
    (QuotientGroup.mk'_surjective (F.subgroupOf (IUPostPopa.N F))).countable
  obtain ⟨J,mJ,hJ⟩ := ij
  obtain ⟨t,ρ,mt,h⟩ := Untwist.untwist (normalSL r)
    (Mixing.bernoulli r (normalSL r).subtype Subtype.val_injective) c mc cc J mJ hJ
  let P (x : Ω r) := (∀ g : Λ r, g • x = x → g = 1) ∧
    ∀ g, c g x = t (g • x) * ρ g * (t x)⁻¹
  have mp : Measurable P :=
    (Measurable.forall fun g : Λ r =>
      ((measurable_id.const_smul g).eq measurable_id).imp measurable_const).and
        (Measurable.forall fun g => (mc g).eq
          (((mt.comp (measurable_const_smul g)).mul measurable_const).mul mt.inv))
  have hp : ∀ᵐ x ∂law r, P x := (free_ae r).and (ae_all_iff.mpr h)
  let S := {x | x ∈ U ∧ ∀ g : Λ r, P (g • x)}
  have pS (x) (hx : x ∈ S) : P x := by simpa only [one_smul] using hx.2 1
  refine ⟨S,t,ρ,fun _ hx => hx.1,mU.inter
    (Measurable.forall fun g : Λ r => mp.comp (measurable_const_smul g)).setOf,
    hU.and (ae_all_iff.mpr fun g : Λ r =>
      (measurePreserving_smul g (law r)).quasiMeasurePreserving.ae hp),
    ?_,fun x hx => (pS x hx).1,mt,fun g x hx => (pS x hx).2 g⟩
  intro g x
  exact ⟨invU g _ x.property.1,fun k => by rw [← mul_smul]; exact x.property.2 _⟩

theorem diagonal_to_exhaustion (r : Cantor)
    (π : G →* Q) (onto : Function.Surjective π) (amen : Amenable π.ker) (F : Subgroup Q)
    (U : Set (Ω r)) (mU : MeasurableSet U) (hU : ∀ᵐ x ∂law r, x ∈ U)
    (invU : ∀ g : Λ r, ∀ x ∈ U, g • x ∈ U)
    (f : Ω r → X) (mf : Measurable fun x : U => f x.val)
    (fib : ∀ y, {x ∈ U | f x = y}.Countable)
    (stab : ∀ x ∈ U, (stabilizer G (f x)).map π = F)
    (c : Λ r → Ω r → D₀ F) (mc : ∀ g, Measurable[inferInstance, ⊤] (c g))
    (cc : ∀ g h x, c (g*h) x = c g (h • x) * c h x)
    (old : ∀ g, ∀ x ∈ U, ∃ a : G, a • f x = f (g • x) ∧ Above π F a (c g x))
    (ij : Intertwines r F c) :
    ∃ (S : Set (Ω r)) (t : Ω r → D₀ F) (ρ : Λ r →* D₀ F) (f' : Ω r → X),
      S ⊆ U ∧ MeasurableSet S ∧ (∀ᵐ x ∂law r, x ∈ S) ∧
      (∀ g : Λ r, ∀ x : S, g • x.val ∈ S) ∧
      (∀ x ∈ S, ∀ g : Λ r, g • x = x → g = 1) ∧
      Measurable[inferInstance, ⊤] t ∧
      (∀ g, ∀ x ∈ S, c g x = t (g • x) * ρ g * (t x)⁻¹) ∧
      (∀ x : S, f' x.val = (IUPostPopa.lift π F onto (t x.val))⁻¹ • f x.val) ∧
      Measurable (fun x : S => f' x.val) ∧ AEMeasurable f' (law r) ∧
      (∀ y : X, {x ∈ S | f' x = y}.Countable) ∧
      (∀ x : S, (stabilizer G (f' x.val)).map π = F) ∧
      (∀ x ∈ S, ∀ y ∈ orbit ρ.ker x, y ∈ S ∧ f' y ∈ orbit π.ker (f' x)) ∧
    ∃ T : Set X, MeasurableSet T ∧ (∀ g : π.ker, ∀ y ∈ T, g • y ∈ T) ∧
      (∀ᵐ x ∂law r, f' x ∈ T) ∧ (∀ᵐ y ∂(law r).map f', y ∈ T) ∧
      (∀ (a : ℕ → π.ker) (w : ℕ → ℝ≥0∞),
        ∀ᵐ y ∂Measure.sum (fun i => w i • ((law r).map f').map (fun x => a i • x)), y ∈ T) ∧
    ∃ R : ℕ → X → X → Prop,
      (∀ n, MeasurableSet {p : X × X | R n p.1 p.2}) ∧
      (∀ n x, R n x x ↔ x ∈ T) ∧
      (∀ n x y, R n x y → R n y x) ∧
      (∀ n x y z, R n x y → R n y z → R n x z) ∧
      (∀ n x, {y | R n x y}.Finite) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y, (∃ n, R n x y) ↔ x ∈ T ∧ y ∈ T ∧ y ∈ orbit π.ker x := by
  obtain ⟨S,t,ρ,sub,mS,hS,inv,free,mt,h⟩ := common_domain r F c mc cc U mU hU invU ij
  have m : Measurable fun x : S => f x.val :=
    mf.comp (measurable_inclusion sub)
  have cf (y : X) : {x ∈ S | f x = y}.Countable := by
    apply (fib y).mono
    intro x hx
    exact ⟨sub hx.1,hx.2⟩
  obtain ⟨f',e⟩ := adjustment_to_exhaustion (law r) π onto amen F S mS hS inv f m
    cf
    (fun x => stab _ (sub x.property)) (fun g x => c g x.val)
    (fun g x => old g _ (sub x.property)) (fun x => t x.val)
    (mt.comp measurable_subtype_coe) ρ (fun g x => h g _ x.property)
  exact ⟨S,t,ρ,f',sub,mS,hS,inv,free,mt,h,e⟩

end IU1075.Source
