import MartinLR.Comparison
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Signed
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}
open FirstJump.Internal (AboveJump Shared)
open FirstJump.Coding.Internal (Majorant)

def Scheduled (F : Real M → M.obj) {K : Real M} (k : Full K) :=
  OrderPieces F k ∧ ∃ E i u β Δ, Data F k E i u β Δ ∧ Majorant (pad (orderGrid Δ)) ∧
    OnCone (Placed F k β Δ i)

theorem through_schedules (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (g : OnCone (Raises F)) (b : FirstJump.Internal.Cofinal (BoundedAt HYP F)) :
    (OnCone (AboveJump F) ∧ FirstJump.Internal.Cofinal (Shared F)) ∨
      ∃ K, ∃ k : Full K, OnCone (BoundedAt (Upper K) F) ∧
        OnCone (fun x => ¬AboveJump F x) ∧ (ProjectedBranch F k ∨ Scheduled F k) := by
  rcases through_distributions ad dc d g b with t|⟨K,k,h,p,w⟩
  · exact .inl t
  refine .inr ⟨K,k,h,p,w.imp_right ?_⟩
  rintro ⟨o,E,i,u,β,Δ,z⟩
  exact ⟨o,E,i,u,β,Δ,z,order_majorant ad z,placed ad dc d g o.1.1 z⟩

theorem through_schedules_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (g : ∃ b, ∀ x, TLe b x → ∀ A, IU823FO.read M G (IU823FO.degree x) = IU823FO.degree A → TLe x A ∧ ¬TLe A x)
    (b : PrintedBound HYP (pull M G)) :
    (∃ b, ∀ x, TLe b x → ∀ A, IU823FO.read M G (IU823FO.degree x) = IU823FO.degree A → TLe (jump x) A) ∨
      ∃ K, ∃ k : Full K, OnCone (fun x => ¬AboveJump (pull M G) x) ∧
        (ProjectedBranch (pull M G) k ∨ Scheduled (pull M G) k) := by
  have d := pull_degree f
  rcases through_schedules ad dc d ((strict_exact d).mpr g) ((bound_exact d).mpr b) with
    ⟨p,_⟩|⟨K,k,_,q,c⟩
  · exact .inl ((jump_exact d).mp p)
  exact .inr ⟨K,k,q,c⟩

end MartinLR.Signed
