import Directed.ProtectionGame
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

theorem exposed_cost (h : Inside f) (u : MapD σ)
    (p : ∀ R, priced σ (ban (runI f (bit R)))) (i : N M) :
    Thin (fun t => exposedAll f i (σ t)) (S i) := by
  let L₀ := fun R t => panel (ban (runI f (bit R)) i) (σ t)
  have b : BiRegion M L₀ := fun r x => panelD
    ((banD (runID h r.bit)).call (Num.const _)) (u x)
  apply union_branches (A₀:=L₀) (n:=S i) b _ (fun x => p x i)
  intro x y t z
  unfold L₀ ban
  rw [I_causal h (bitIn x) (bitIn y) (n:=S i) t]
  exact id

theorem summable_avoid (ad : AD M) (h : ChoiceDef M L)
    (p : ∀ i, Thin (L i) (S i)) :
    AE (fun z => ∃ k, ∀ i, k < i → ¬L i z) := by
  intro k
  have d : ChoiceDef M (fun i => L (plus k i)) := fun i z => h ((Num.const _).add i) z
  apply (thin_sum (k:=k) ad d (fun i => by rw [ps]; exact p _)).sub
  intro x t
  apply byContradiction
  intro v
  apply t
  refine ⟨k,fun i l => ?_⟩
  obtain ⟨j,rfl⟩ := apart (le_of_lt l)
  exact fun y => v ⟨j,y⟩

theorem escapes_full (ad : AD M) (h : Inside f) (u : MapD σ)
    (p : ∀ R, priced σ (ban (runI f (bit R)))) :
    law σ (escapesAll f) :=
  summable_avoid (L:=fun i x => exposedAll f i (σ x)) ad
    (fun i x => exposedD h i (u x)) (exposed_cost h u p)

theorem no_block (ad : AD M) (u : MapD σ) (q : AC (idealFull F) (law σ))
    (r : regular F) (h : Inside f)
    (w : ∀ p q, Inside p → Inside q → PlaysI f p q → payoff F σ p q) : False := by
  have v (R) := w (runI f (bit R)) (bit R) (runI_in h (bitIn R)) (bitIn R) (playsI h (bitIn R))
  obtain ⟨Y,t⟩ := q _ (escapesR h) (escapes_full ad h u (fun R => (v R).1))
  obtain ⟨C,y⟩ := r.2.2
  let X := join Y (join C (code f))
  have a : TLe (code f) X := (join_r _ _).trans (join_r _ _)
  have c : Inside (ban (runI f (bit X))) := graph_exists
    (((FnV.fixed (runI_in h (bitIn X))).call (Num.norm (V.root M)).s).hi)
  apply (v X).2
  apply (r.2.1 _ _ (run_degree (codeRead h a)) _ (rejectsR c)).mpr
  apply ((y X ((join_l _ _).trans (join_r _ _))).1.filter ad).upward _ _
    (escapesR h) (rejectsR c) (t X (join_l _ _))
  rintro _ ⟨k,l⟩
  exact ⟨k,fun i b z => l i b ⟨X,z⟩⟩

end Observation

end Directed
