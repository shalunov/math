import Directed.CommonChallenge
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
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def lockStep (f : Fn M) (V : Real M) (i s : N M) :=
  let p := petition f V i s
  cp s (cp p (moveII f i s p))

theorem lockD (h : Inside f) (V : Real M) : Step (lockStep f V) :=
  fun i s =>
    let p := petitionD h V i s
    s.cp (p.cp ((FnV.fixed h).call ((i.cp s).cp p)))

theorem blended_open (ad : AD M) (d : FilterLaw D₀) (h : Inside f)
    (a : comprehensive D₀ f) (r : ∀ j, responseLaw f j (entry M I j))
    (v : law (blended M I) (OpenAt V 0)) : D₀ (OpenAt V 0) := by
  let y := iter 0 (lockStep f V)
  let p := fun i => petition f V i (y i)
  let q := fun i => moveII f i (y i) (p i)
  have b : Step (lockStep f V) := lockD h V
  let z := Num.norm (IU823FO.V.root M)
  have t : Inside y := graph_exists (Num.iter (s:=fun _ => lockStep f V) (Num.const _) z
    (b (Num.norm (IU823FO.V.last _)).up (Num.norm (IU823FO.V.last _))))
  have s : Inside p := graph_exists (petitionD h V z ((FnV.fixed t).call z))
  have c : Inside q := graph_exists ((FnV.fixed h).call ((z.cp ((FnV.fixed t).call z)).cp
    ((FnV.fixed s).call z)))
  have l (i) : history p q i = y i := hist_calc s c t (iter_zero _ b) (iter_succ _ b) i
  have u : PlaysII f p q := by intro i;rw [l];rfl
  have w (i) := petition_ok ad h r v i (y i)
  obtain ⟨g,e⟩ := a p q s c u (fun i => (w i).1)
  apply d.upward _ _ (fun x => coveredDef (FnV.fixed c) x) (openR _ _) e
  rintro X ⟨k,m⟩
  exact (w (S k)).2 (g _) X (m _ (next _))

theorem detects_open (ad : AD M) (a : classD D₀) (d : FilterLaw D₀) (t : tested D₀) :
    ∃ σ, MapD σ ∧ ∀ V, law σ (OpenAt V 0) → D₀ (OpenAt V 0) := by
  obtain ⟨f,h,w⟩ := win_full ad a t
  obtain ⟨I,r⟩ := response_rows ad h
  exact ⟨_,blendedD M I,fun _ => blended_open ad d h w r⟩

end Game

end Observation

end Directed
