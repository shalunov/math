import Directed.LotteryStep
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}

def round (f : Fn M) (H : M.obj) (b : Fn M) (i s : N M) :=
  let p := request f H b i s
  cp s (cp p (moveII f i s p))

theorem rounds (h : Inside f) (H : M.obj) (v : Inside b) : Step (round f H b) :=
  fun i s =>
    let p := requestD h H v i s
    s.cp (p.cp ((FnV.fixed h).call ((i.cp s).cp p)))

theorem forces_slow (h : Inside f) (w : wins D₀ f) (a : FilterLaw D₀)
    (p₀ : ∀ j, D₀ (OpenAt (entry M H j) 0))
    (q : ∀ i s, suitable D₀ f i s (entry M H (cp i s))) : slow D₀ := by
  refine ⟨H,p₀,fun b v m => ?_⟩
  let y := iter 0 (round f H b)
  let p := fun i => request f H b i (y i)
  let g := fun i => moveII f i (y i) (p i)
  have d : Step (round f H b) := rounds h H v
  let z := Num.norm (V.root M)
  have t : Inside y := graph_exists (Num.iter (s:=fun _ => round f H b) (Num.const _) z
    (d (Num.norm (V.last _)).up (Num.norm (V.last _))))
  have r : Inside p := graph_exists (requestD h H v z ((FnV.fixed t).call z))
  have c : Inside g := graph_exists ((FnV.fixed h).call ((z.cp ((FnV.fixed t).call z)).cp
    ((FnV.fixed r).call z)))
  have l (i) : history p g i = y i := hist_calc r c t (iter_zero _ d) (iter_succ _ d) i
  have B : PlaysII f p g := by intro i;rw [l];rfl
  obtain ⟨u,e⟩ := w p g r c B (fun i => (chosen h v q i (y i)).1)
  have U : Region M (fun x => ∃ k, ∀ j, k < j → short H b j x) := by
    intro Γ A _ x
    apply D.exN
    apply D.allN
    let j := Num.norm (V.last A.up)
    exact ((Num.norm (V.last A)).up.lt j).imp (shortD v H j x.up.up)
  apply e
  apply a.upward _ _ U (rejectsR c) m
  rintro x ⟨k,o⟩
  refine ⟨k,fun i b => (chosen h v q i (y i)).2 (u i) x (o _ (tll b ?_))⟩
  simpa only [lo_cp] using lo_le (cp i (y i))

/-- Reduction to finite-lottery duality and the eventual bound for
the least approximation stages of a countable full open family. -/
theorem alternatives (ad : AD M) (dc : DC M) (a : classD D₀) (b : FilterLaw D₀)
    (r : ¬D₀ (fun _ => False)) (t : tested D₀) :
    (∃ σ, MapD σ ∧ AC (law σ) D₀) ∨ dualFailure M ∨ slow D₀ := by
  by_cases u : ∃ σ, MapD σ ∧ AC (law σ) D₀
  · exact .inl u
  by_cases v : dualFailure M
  · exact .inr (.inl v)
  obtain ⟨f,h,w⟩ := lottery ad a b r t
  obtain ⟨H,p₀,q⟩ := suitable_family ad dc a b u v h
  exact .inr (.inr (forces_slow h w b p₀ q))

end Game

end Observation

end Directed
