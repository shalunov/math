import CohenInternal.Varying
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

open IU823FO.Machine (Smallest)

open Representation (indexed)

/-- Each realized target bin can be hit at every sufficiently large
depth, with an arbitrarily small exceptional set of final tapes. -/
theorem one_bin (ad : AD M) (den : Density M) {r d : Op M}
    (l : ReverseTable (indexed (hi (hi (hi e)))) p)
    (f : MixForward A n e p r)
    (z : Output (lo e) (join (bank A T n n) G) Z) (j u b : N M) :
    ∃ k Q, Thin Q b ∧ ∀ m, k ≤ m → ∀ t, lo t = m → (∀ w, Mask (hi t) w ↔ w = Cyl Z m) →
      ∀ R, MixEscape A n e r d j T G R → ¬Q R →
      Hits r (graph (join (join (bank A T n n) G) R)) (cp (cp j t) u) := by
  let X := join (bank A T n n) G
  obtain ⟨k,h⟩ := uniform_decay ad den (indexed (hi (hi (hi e)))) A X Z (lo (hi e))
    (S (plus (S j) (S u))) b
  refine ⟨k,_,h,?_⟩
  rintro m v t a c R ⟨⟨Z',V,Y,q,_,g,h,_,s,y⟩,_⟩ o
  have r₀ : Fiber (indexed (lo e)) (bank A T n n) Z G := z
  have h₀ := r₀.unique q
  subst Z'
  have x := (Safe.grow (not_not.mp o) v) V g y
  exact mixed_hit l f g h s ((c _).mpr (by rw [a])) (singleton_cheap c x)

end CohenWords.Internal
