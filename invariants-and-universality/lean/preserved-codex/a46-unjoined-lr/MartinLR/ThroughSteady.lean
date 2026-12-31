import MartinLR.SpaceAverage
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Space
open MartinLR.Time
open Classical Computes
open MartinLR.Hyp (Full)
open FirstJump.Majorants.Internal
open FirstJump.Majorants.Internal.L2 (list)
open FirstJump.Internal.Shifted (tables AE)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution MartinLR.Rates
open MartinLR.Recovery.Hidden
open FirstJump.Coding.Internal
open Rounding
open RR.Internal.Listing.Lottery.Grid (digit digit_get digitD draw_design)
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M}
variable {a b c d e i j n q g w k l p h L B d' k' : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K I₁ I₂ I₃ I₄ I₅ : Γ → N M}
variable {f u₀ t₀ : Fn M} {K₀ : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
variable {G V : Real M → N M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5800
variable {a' b' : N M}

open MartinLR.Signed (pad schedule orderGrid pad_def)
open MartinLR.Tables (sizeAt rateAt)
open MartinLR.Tables (entry)
variable {o : N M} {G₀ : Real M → N M}
open Signed (frozen order_def order_majorant)
open Weighted (Ordering)
open FirstJump.Internal.Shifted (fubini_out fubini_in)
open RR.Internal.Consumer RR.Internal.Chart

variable {a₁ a₂ b₁ b₂ t₁ t₂ f₁ f₂ : N M}
open MartinLR.Steady (FixedStage SpatialStatement)

open FirstJump.Internal (AboveJump Shared Cofinal)
open MartinLR.Hyp MartinLR.Replay
open MartinLR.Signed (orderGrid)

/-- All internal program indices and all genuine orders, with the schedule
taken from the actual distribution. -/
theorem steady (ad : AD M) (h : Data F v₀ E i u β Δ)
    (b : Ordering n g) (e l : N M) :
    AE (Rates.Steady Δ (schedule (orderGrid Δ)) e n l g) :=
  Time.steady_of_spatial ad h b e l
    (fun d => fixed ad h (clock (pad_def (order_def h))) _ _ _ _ d _)

theorem genuine_ordering (ad : AD M) (h : Data F v₀ E i u β Δ)
    (_w : g < orderLimit n) (b : Ordering n g) (l : N M) :
    AE (Rates.Steady Δ (schedule (orderGrid Δ)) (lo (hi (lo i))) n l g) :=
  steady ad h b _ _

theorem no_failure (ad : AD M) (h : Data F v₀ E i u β Δ) :
    ¬Rates.Failure Δ i := by
  rintro ⟨n,l,g,w,b,v⟩
  exact v (genuine_ordering ad h w b l)

/-- The actual first-row expansion gives cofinal reports whenever the
expanded ordered branch is present. -/
theorem ordered_reports (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (g : OnCone (Raises F)) (o : OrderedBranch F (first_full v₀)) :
    Cofinal (Reported F K₀) := by
  obtain ⟨E,i,u,β,Δ,h⟩ := distribution o ad dc d g
  exact Classical.byContradiction fun q =>
    no_failure ad h (single_order (v₀:=v₀) ad d h (unresolved (v₀:=v₀) ad dc d g o.1 h q))

theorem through_steady (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt HYP F)) :
    (OnCone (AboveJump F) ∧ Cofinal (Shared F)) ∨
      ∃ K, ∃ k : Full K, OnCone (BoundedAt (Upper K) F) ∧
        OnCone (fun x => ¬AboveJump F x) ∧ OrderedBranch F (first_full k) ∧
        Cofinal (Reported F K) := by
  rcases through_rates ad dc d g b with w|⟨K,k,t,q,a,c⟩
  · exact .inl w
  refine .inr ⟨K,k,t,q,a,?_⟩
  rcases c with c|⟨E,i,u,β,Δ,h,_,_,v⟩
  · exact c
  exact False.elim (no_failure ad h v)

theorem through_steady_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (g : ∃ b, ∀ x, TLe b x → ∀ A, IU823FO.read M G (IU823FO.degree x) = IU823FO.degree A →
      TLe x A ∧ ¬TLe A x)
    (b : PrintedBound HYP (pull M G)) :
    (∃ b, ∀ x, TLe b x → ∀ A, IU823FO.read M G (IU823FO.degree x) = IU823FO.degree A →
      TLe (jump x) A) ∨
      ∃ K, Full K ∧ OnCone (fun x => ¬AboveJump (pull M G) x) ∧
        OnCone (Preserves (pull M G)) ∧ Cofinal (Reported (pull M G) K) := by
  have d := pull_degree f
  rcases through_steady ad dc d ((strict_exact d).mpr g) ((bound_exact d).mpr b) with
    ⟨p,_⟩|⟨K,k,_,q,a,c⟩
  · exact .inl ((jump_exact d).mp p)
  exact .inr ⟨K,k,q,a.1,c⟩

theorem reports (ad : AD M) (dc : DC M) (d : DegreeMap F)
    (g : OnCone (Raises F)) (b : Cofinal (BoundedAt HYP F)) (v : ¬OnCone (AboveJump F)) :
    ∃ K, Full K ∧ OnCone (Preserves F) ∧ Cofinal (Reported F K) := by
  rcases through_steady ad dc d g b with ⟨p,_⟩|⟨K,k,_,_,a,c⟩
  · exact False.elim (v p)
  exact ⟨K,k,a.1,c⟩

end MartinLR.Space
