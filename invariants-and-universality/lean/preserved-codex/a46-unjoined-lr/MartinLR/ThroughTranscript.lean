import MartinLR.Reported
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Replay
open Classical Computes Hyp
open FirstJump.Internal (AboveJump Shared Cofinal cone_cofinal)
open Signed Distribution
open FirstJump.Coding.Internal (Majorant clock v)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Minima.Internal (RandomMinimum)
universe u
variable {M : Model.{u}} {w x y z r s t m P K : Real M} {i j k l d n e g : N M}
variable {Γ : Type u} {A : Ctx M Γ} {X Y Z : Γ → Real M} {I J : Γ → N M}
variable {F : Real M → M.obj} {f h : Fn M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {E A₀ : Real M} {β Δ u : Real M → Real M} {v₀ : Full K}
open Tables (Accurate Library catalog)

/-- Transfer can now use fixed-order cofinal reports. The other
possibility is the failure of a simultaneous section approximation. -/
def Remaining (F : Real M → M.obj) {K : Real M} (k : Full K) :=
  OrderedBranch F (first_full k) ∧ (Cofinal (Reported F K) ∨
    ∃ E i u β Δ, Data F (first_full k) E i u β Δ ∧ Majorant (Signed.pad (orderGrid Δ)) ∧
      OnCone (Unresolved F k β Δ i))

theorem through_transcript (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt HYP F)) :
    (OnCone (AboveJump F) ∧ Cofinal (Shared F)) ∨
      ∃ K, ∃ k : Full K, OnCone (BoundedAt (Upper K) F) ∧
        OnCone (fun x => ¬AboveJump F x) ∧ Remaining F k := by
  by_cases h : OnCone (AboveJump F)
  · exact .inl ⟨h,common_cofinal h⟩
  obtain ⟨K,k,a,p,o⟩ := prefixed ad dc d g b h
  refine .inr ⟨K,k,a,p,o,?_⟩
  by_cases q : Cofinal (Reported F K)
  · exact .inl q
  obtain ⟨E,i,u,β,Δ,t⟩ := distribution o ad dc d g
  exact .inr ⟨E,i,u,β,Δ,t,order_majorant ad t,unresolved ad dc d g o.1 t q⟩

theorem through_transcript_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (g : ∃ b, ∀ x, TLe b x → ∀ A, read M G (degree x) = degree A → TLe x A ∧ ¬TLe A x)
    (b : PrintedBound HYP (pull M G)) :
    (∃ b, ∀ x, TLe b x → ∀ A, read M G (degree x) = degree A → TLe (jump x) A) ∨
      ∃ K, ∃ k : Full K, OnCone (fun x => ¬AboveJump (pull M G) x) ∧
        Remaining (pull M G) k := by
  have d := pull_degree f
  rcases through_transcript ad dc d ((strict_exact d).mpr g) ((bound_exact d).mpr b) with
    ⟨p,_⟩|⟨K,k,_,q,c⟩
  · exact .inl ((jump_exact d).mp p)
  exact .inr ⟨K,k,q,c⟩

end MartinLR.Replay
