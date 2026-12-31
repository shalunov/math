import Directed.TwistLevel
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Binary
open Predictor Tensor RR.Internal.Reading
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ c₁ c₂ : N M}
variable {P₁ P₂ : Track M} {D₀ : Real M → Prop} {Φ : Real M → Real M}
variable {τ : N M → Real M → N M} {S₀ : N M → Real M → Real M}
open PrefixGap
variable {g : Fn M}

theorem twist_cyl (u : safe r n) (X : Real M) :
    Cyl (twist r (sample (Cyl X n))) n = Cyl (twist r X) n :=
  (cyl_eq (twist_safe u (agreeCyl (sample_mem _)))).symm

theorem push_size (u : safe r n) (a : Region M D₀) :
    size (fun x => D₀ (twist r x)) n ≤ size D₀ n := by
  have d : Region M (fun x => D₀ (twist r x)) := fun x => a (twistD _ x)
  let g := fun w => Cyl (twist r (sample w)) n
  have i : Inside g :=
    graph_exists (cylD (twistD _ (sampleD (Num.norm (V.root M)))) (Num.const n))
  apply (size_card d n).le (size_card a n) i
  · rintro _ ⟨x,rfl,h⟩
    exact ⟨_,twist_cyl u x,h⟩
  rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩ h
  have v := congrArg g h
  simp only [g,twist_cyl u,twist_twice] at v
  exact v

theorem safe_size (u : safe r n) (a : Region M D₀) :
    size (fun x => D₀ (twist r x)) n = size D₀ n := by
  apply anti (push_size u a)
  have d : Region M (fun x => D₀ (twist r x)) := fun x => a (twistD _ x)
  simpa only [twist_twice] using push_size (D₀:=fun x => D₀ (twist r x)) u d

theorem size_s (a : Region M D₀) (s : Local n D₀) :
    size D₀ (S n) = 2*size D₀ n := by
  rw [show S n = plus n 1 by rw [succ_add,plus_eq];grind only,size_scale a s,
    ←power_left,mul_eq,show pow (1:N M) = 2 from
      (double_power 0).trans (by rw [show pow (0:N M) = 1 from stretch_zero 1];grind only)]

theorem twist_size (a : Region M D₀) (s : Local n D₀) (r : N M) :
    size (fun x => D₀ (twist r x)) (S n) = 2*size D₀ n := by
  rcases double_safe r n with u|u
  · have d : Region M (fun x => D₀ (twist r x)) := fun x => a (twistD _ x)
    have t : Local n (fun x => D₀ (twist r x)) := fun _ _ v => s _ _ (twist_safe u v)
    rw [size_s d t,safe_size u a]
  exact (safe_size u a).trans (size_s a s)

theorem twist_thin (r : N M) (q : Thin D₀ k) : Thin (fun x => D₀ (twist r x)) k := by
  obtain ⟨B,b,h⟩ := q
  let E := fun n x => stage B k n (twist r x)
  have d : ChoiceDef M E := fun i x => stageD (RV.const B) (Num.const k) i (twistD _ x)
  have l (n) : Local (S n) (E n) := fun _ _ a => stageL _ _ _ _ _ (twist_next _ a)
  have t : nested E := fun i x a => stage_mono i _ a
  have v (n) : Thin (E n) k := by
    apply Reading.clopen_thin (fun x => d (Num.const _) x) (l _)
    have p : Thin (stage B k n) k := ⟨B,b,fun x => stage_open x⟩
    have z := clopen_price (stageR _ _ _) (stageL _ _ _) p
    unfold E
    rw [twist_size (stageR _ _ _) (stageL _ _ _),double_power,←power_right,mul_eq]
    rw [←power_right,mul_eq] at z
    apply pad _ _ _ (mul_lle 2 z)
    grind only
  exact (union_price d t (fun i x u => ⟨_,fun y g => l i x y g u⟩) v).sub
    fun _ e => (covered _ _ _).mp (h _ e)

end Binary

end Directed
