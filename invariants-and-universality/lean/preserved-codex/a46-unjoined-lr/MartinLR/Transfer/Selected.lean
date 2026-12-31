import MartinLR.Transfer.SelectedBase
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Reports
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

open IU8114.Finite
variable {e : N M} {T : Real M} {E : Real M → Prop}

open MartinLR.Hyp Pool Hierarchy
open Visits.Book.Slots.Forecast.Numeric
variable {K : Real M} {G : FirstJump.AttainmentInternal.Graph M}
variable {F : Real M → M.obj} {D d u v A₀ : Real M}

namespace Selection
variable {I H J : Γ → N M} {R S₀ T' U' : Γ → Real M} {W : Γ → Fn M}
variable {h : Full K} {z₀ : Real M} {q : N M} {Y : Real M}

variable {g β : Real M → Real M} {p l : N M}


theorem exclude_selected (ad : AD M) (d : DegreeMap F) (growth : OnCone (Raises F))
    (prs : OnCone (Preserves F)) (adj : OnCone (fun x => ∀ j,
      Thin (fun r => ¬∀ A, F x=degree A → F (join x r)=degree (join A r)) j))
    (h : Full K) (i : N M) (g : Real M → Real M)
    (p : Field (fun t => (g t).v)) (c : Prefix g)
    (same : OnCone (fun t => degree t=degree (g t))) :
    ¬∀ y, ∃ A, F (g y)=degree A ∧ Record h i (g y) A := by
  intro all
  obtain ⟨base,z⟩ := exclude_at ad h p c (lo i=0) (hi i)
  obtain ⟨w,l⟩ := onCone_inter growth (onCone_inter prs (onCone_inter adj same))
  let x := join base w
  obtain ⟨f,e,v,_⟩ := (l x (join_r _ _)).1
  have t (r) := (l (join x r) ((join_r base w).trans (join_l _ _))).2
  have a (j) : Thin (fun r => F (join x r) ≠ degree (join f r)) j :=
    ((l x (join_r _ _)).2.2.1 j).sub (fun _ b g => b (g _ e))
  have mn (r) : ∃ m, Minimum (join x r) m := by
    have one : (1 : N M) < pow 1 := by
      rw [pow, show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
      exact next _
    exact least_closed (survivor one (fun n => (FirstJump.Minima.Internal.universal (join x r)).2.1 0 n))
  apply z x (join_l _ _) F f v a mn (fun r => (t r).1) (fun r => (t r).2.2)
  intro r
  obtain ⟨A,b,m⟩ := all (join x r)
  exact ⟨A,(d.2.2 _ _ (t r).2.2).trans b,m⟩
end Selection
end Reports
end MartinLR.Transfer
