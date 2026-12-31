import CohenInternal.ReverseBudget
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

open Representation (indexed)

theorem constrained_mixed (ad : AD M) (den : Density M) (f : ¬MixFull A W n) :
    ∃ U, EndsCL W n U ∧ ∃ e p r d,
      ReverseTable (indexed (hi (hi (hi e)))) p ∧ MixForward A n e p r ∧
      SearchSpec A U (S (S n)) r d ∧ ∃ j w,
        High W n w (fun T => Typical (look w n)
          (fun g => Relative99 (MixEscape A n e r d j T g) (look w (S n)))) ∧
        ¬∃ t, Accepted U (S (S n)) r (cp (cp j t) w) A := by
  obtain ⟨U,g,e,v⟩ := mix_obstruction ad den f
  obtain ⟨p,t⟩ := reverse_table (indexed (hi (hi (hi e))))
  obtain ⟨r,d,b,j,k⟩ := v p (t.paid A)
  exact ⟨U,g,e,p,r,d,t,b,j,k⟩

theorem mixed_hit {V Y : Real M} {j t u : N M}
    (l : ReverseTable (indexed (hi (hi (hi e)))) p)
    (f : MixForward A n e p q)
    (g : Output (lo (hi e)) (join (join (bank A T n n) G) R) V)
    (h : Output (lo (hi (hi e))) (join (join (bank A T n n) G) R) Y)
    (d : Output (hi (hi (hi e))) (join (join A V) Y) Z)
    (a : Mask (hi t) (Cyl Z (lo t)))
    (b : ∀ k, Cheap (indexed (hi (hi (hi e)))) j t u (Cyl (join A V) k) k) :
    Hits q (graph (join (join (bank A T n n) G) R)) (cp (cp j t) u) :=
  (f _ _ _ _ _ g h _).mpr (l.success d a b)

end CohenWords.Internal
