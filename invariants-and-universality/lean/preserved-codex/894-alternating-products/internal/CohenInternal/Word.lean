import CohenInternal.MixedEnd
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

/-- Both clauses on the very same earlier tuples and category bank. -/
theorem theorem_3_1 (ad : AD M) (den : Density M) (A W : Real M) (n : N M) :
    Full W n (fun T => Usually (fun G =>
      Category A (bank A T n n) G ∧ Almost (Mixed A (bank A T n n) G))) := by
  apply Full.mono (Full.both (category_word ad den A W n) (mixed_word ad den A W n))
  rintro T ⟨⟨X,v,f⟩,Y,u,g⟩
  obtain ⟨B,b,c⟩ := combine_dense v u
  exact ⟨B,b,fun i h => ⟨f i (c i h).1,g i (c i h).2⟩⟩

/-- The full-tuple clause of the weak-three upgrade. -/
theorem lemma_3_3 (ad : AD M) (den : Density M) (A W : Real M) (n : N M) :
    Full W n (fun T => Usually (fun G => ∀ R,
      WeakThree (join (bank A T n n) G) R → Mixed A (bank A T n n) G R)) :=
  (mixed_word_weak ad A W n).mp (mixed_word ad den A W n)

/-- One function inside M for the given base. Neither the word nor
its length is part of the input to this function. -/
theorem corollary_3_2 (ad : AD M) (den : Density M)
    (gen : ∀ X : Real M, ∃ B : Real M, Dense B ∧ ∀ G, AllOpen B G → OneGeneric X G)
    (A : Real M) :
    ∃ F : M.obj,
      (∀ X : Real M, ∃ y, M.atPair F (degree X) y ∧ ∀ z, M.atPair F (degree X) z → z = y) ∧
      ∀ W n, Alternates W n → Full W n (fun T =>
        ∃ L D₀, M.atPair F (degree (bank A T n n)) (M.ordered n.v (M.ordered L D₀)) ∧
        (∀ i : N M, M.mem i.v L ↔ i < n ∧ bit W i = 1) ∧
        (∀ z, M.mem z D₀ ↔ ∃ i, i ≤ n ∧ z = M.ordered i.v (degree (bank A T n i)))) :=
  rule_from_word ad A gen (category_word ad den A) (mixed_word ad den A)

theorem decode_word (ad : AD M) (den : Density M)
    (gen : ∀ X : Real M, ∃ B : Real M, Dense B ∧ ∀ G, AllOpen B G → OneGeneric X G)
    (A : Real M) (a : Alternates W n) : Full W n (ReadsWord A W n) :=
  decode_from_word ad a gen (fun _ _ _ => category_word ad den _ _ _)
    (fun _ _ _ => mixed_word ad den _ _ _)

end CohenWords.Internal
