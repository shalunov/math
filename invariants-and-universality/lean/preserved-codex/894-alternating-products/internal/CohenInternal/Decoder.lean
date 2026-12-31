import CohenInternal.MeasureDraw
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

/-- The finite conjunction of the observations lives inside the model. -/
theorem all_prefixes (ad : AD M) (a : Alternates W n)
    (g : ∀ X : Real M, ∃ B : Real M, Dense B ∧ ∀ G, AllOpen B G → OneGeneric X G)
    (cat : ∀ i, i < n → bit W i ≠ 1 → CatFull A W i)
    (mix : ∀ i, S i < n → bit W (S i) = 1 → MixFull A W i) :
    Full W n (LocalFacts A W n) := by
  let P := fun i => i ≤ n → Full W i (Good A W n i)
  have v : ∀ i, P i := by
    intro i
    apply D.ind (r:=P) _ _ _ i
    · let j := Num.norm (V.root M)
      exact (j.le (Num.const n)).imp
        (fullD W j (E:=Good A W n) (fun l t => goodD A W n l t))
    · intro _
      exact (full_zero _ _).mpr fun _ h => (lt0 _ h).elim
    intro j ih l
    have u := Sle.mp l
    by_cases b : bit W j = 1
    · apply good_fair ad a (ih (.inr u)) b u
      rintro k rfl
      exact mix k u b
    exact good_category g (ih (.inr u)) b u (cat j u b)
  exact v n (refl _)

theorem decode_from_word (ad : AD M) (a : Alternates W n)
    (g : ∀ X : Real M, ∃ B : Real M, Dense B ∧ ∀ G, AllOpen B G → OneGeneric X G)
    (cat : ∀ i, i < n → bit W i ≠ 1 → CatFull A W i)
    (mix : ∀ i, S i < n → bit W (S i) = 1 → MixFull A W i) :
    Full W n (ReadsWord A W n) := (all_prefixes ad a g cat mix).mono fun _ => read_local a

/-- The rule is chosen once for each base degree. Its only argument is
the final degree. This is the implication from Theorem 3.1 to Corollary 3.2. -/
theorem rule_from_word (ad : AD M) (A : Real M)
    (g : ∀ X : Real M, ∃ B : Real M, Dense B ∧ ∀ G, AllOpen B G → OneGeneric X G)
    (cat : ∀ (W : Real M) (i : N M), CatFull A W i)
    (mix : ∀ (W : Real M) (i : N M), MixFull A W i) :
    ∃ F : M.obj,
      (∀ X : Real M, ∃ y, M.atPair F (degree X) y ∧ ∀ z, M.atPair F (degree X) z → z = y) ∧
      ∀ W n, Alternates W n → Full W n (fun T =>
        ∃ L D₀, M.atPair F (degree (bank A T n n)) (M.ordered n.v (M.ordered L D₀)) ∧
        (∀ i : N M, M.mem i.v L ↔ i < n ∧ bit W i = 1) ∧
        (∀ z, M.mem z D₀ ↔ ∃ i, i ≤ n ∧ z = M.ordered i.v (degree (bank A T n i)))) := by
  obtain ⟨F,f⟩ := internal_rule (degree A)
  refine ⟨F,fun X => ⟨_,(f X _).mpr rfl,fun y h => (f X y).mp h⟩,fun W n a => ?_⟩
  apply (decode_from_word ad a g (fun i _ _ => cat W i) (fun i _ _ => mix W i)).mono
  intro T h
  obtain ⟨l,k,u⟩ := h
  refine ⟨_,_,(f _ _).mpr ?_,k,u⟩
  unfold rule
  rw [l]

end CohenWords.Internal
