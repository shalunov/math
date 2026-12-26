import IU1075Bridge
import IU1075Square

/-! The exact remaining diagonal problem and its application. The old arguments
for the strict mover read are unchanged. No transfer, chart or intertwiner
is an additional input. The downstream proof invokes the original warm join. -/
namespace IU1075.Source
open MeasureTheory MulAction Set InvariantsUniversality.JPCube
open IUPostPopa (D₀ Above)
open scoped ENNReal

variable {Q G X : Type} [Group Q] [Countable Q] [Group G] [Countable G]
  [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]

theorem intertwines (r : Cantor) (F : Subgroup Q)
    (c : Λ r → Ω r → D₀ F) (mc : ∀ g, Measurable[inferInstance, ⊤] (c g))
    (cc : ∀ g h x, c (g*h) x = c g (h • x) * c h x) :
    Intertwines r F c :=
  intertwines_of_kazhdan r Cert.sl_kazhdan F c mc cc

theorem bernoulli_untwist (r : Cantor) (F : Subgroup Q)
    (c : Λ r → Ω r → D₀ F) (mc : ∀ g, Measurable[inferInstance, ⊤] (c g))
    (cc : ∀ g h x, c (g*h) x = c g (h • x) * c h x)
    (U : Set (Ω r)) (mU : MeasurableSet U) (hU : ∀ᵐ x ∂law r, x ∈ U)
    (invU : ∀ g : Λ r, ∀ x ∈ U, g • x ∈ U) :
    ∃ (S : Set (Ω r)) (t : Ω r → D₀ F) (ρ : Λ r →* D₀ F),
      S ⊆ U ∧ MeasurableSet S ∧ (∀ᵐ x ∂law r, x ∈ S) ∧
      (∀ g : Λ r, ∀ x : S, g • x.val ∈ S) ∧
      (∀ x ∈ S, ∀ g : Λ r, g • x = x → g = 1) ∧
      Measurable[inferInstance, ⊤] t ∧
      ∀ g, ∀ x ∈ S, c g x = t (g • x) * ρ g * (t x)⁻¹ :=
  common_domain r F c mc cc U mU hU invU (intertwines r F c mc cc)

theorem movers_to_exhaustion (r : Cantor)
    (π : G →* Q) (onto : Function.Surjective π) (amen : Amenable π.ker) (F : Subgroup Q)
    (U : Set (Ω r)) (mU : MeasurableSet U) (hU : ∀ᵐ x ∂law r, x ∈ U)
    (invU : ∀ g : Λ r, ∀ x ∈ U, g • x ∈ U)
    (f : Ω r → X) (mf : Measurable fun x : U => f x.val)
    (fib : ∀ y, {x ∈ U | f x = y}.Countable)
    (stab : ∀ x ∈ U, (stabilizer G (f x)).map π = F)
    (c : Λ r → Ω r → D₀ F) (mc : ∀ g, Measurable[inferInstance, ⊤] (c g))
    (cc : ∀ g h x, c (g*h) x = c g (h • x) * c h x)
    (old : ∀ g, ∀ x ∈ U, ∃ a : G, a • f x = f (g • x) ∧ Above π F a (c g x)) :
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
      ∀ x y, (∃ n, R n x y) ↔ x ∈ T ∧ y ∈ T ∧ y ∈ orbit π.ker x :=
  diagonal_to_exhaustion r π onto amen F U mU hU invU f mf fib stab c mc cc old
    (intertwines r F c mc cc)

end IU1075.Source
