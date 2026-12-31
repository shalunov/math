import MartinLR.LawCapture
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Distribution
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Refines present)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}} {b B m r s t v x y E : Real M} {d e g i j n q w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
variable {f a : Fn M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open RR.Internal.Cubical RR.Internal.Rounding
open FirstJump.Internal.Shifted (BiRegion bracketTable cutAt cutAt_spec brackets_recovered)

open FirstJump.Internal.Shifted (tables bracketTableD)

open Hyp
variable {K₀ : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}

structure Data (F : Real M → M.obj) {K : Real M} (v : Full K) (E : Real M) (i : N M)
    (u β Δ : Real M → Real M) : Prop where
  events : Encodes E
  rows : RankData F (suffixOrder v) (Law E) i u β Δ
  graph : L2.Graph (tables Δ)
  continuous : L2.Continuous (tables Δ)
  record : ∀ x, Chart.record (tables Δ x) = Δ x
  analytical : ∀ x, Conclusion E levelZero (β x) (tables Δ x)
  probability : ∀ y d x k p l,
    sigma l (fun g => L2.approx (tables Δ y) (cp d g) k p x) ≤ pow p
  actual : ∀ y m d g s, Emits (β y) (Δ y) m (lo d) (hi d) g s →
    ∃ n, ∀ k p, n ≤ k → pow p ≤ S (L2.approx (tables Δ y) (cp d g) k p (join m s))
  sample : OnCone (fun x => PassageAt F v (β ∘ join x) (Δ ∘ join x) i x)

theorem distribution (h : OrderedBranch F v₀) (ad : AD M) (dc : DC M)
    (a : DegreeMap F) (g : OnCone (Raises F)) :
    ∃ E i u β Δ, Data F v₀ E i u β Δ := by
  obtain ⟨E,e⟩ := encode M
  obtain ⟨i,u,β,Δ,p,q⟩ := h.passage ad dc a g (lawD E) (law_coordinates E) e.nonempty
  have v (x) := (p.member x).canonical
  have t (x) : Chart.record (tables Δ x) = Δ x := (v x).2.2
  refine ⟨E,i,u,β,Δ,e,p,?_,?_,t,fun x => conclusion ad (trimmed E) (v x).1,
    fun y d x k p l => (v y).2.1 d x k p l,fun y m d g s => e.concentrates (p.member y),q⟩
  · intro Γ C X l
    exact bracketTableD (x:=fun z => Δ (X z)) (p.charts.graph l)
  intro x n
  obtain ⟨l,b⟩ := p.valid.2 x n
  refine ⟨l,fun y f => ?_⟩
  rw [t,t]
  exact (b y (fun i w => (f i w).symm)).2

theorem through_distributions (ad : AD M) (dc : DC M) (a : DegreeMap F)
    (g : OnCone (Raises F)) (b : FirstJump.Internal.Cofinal (BoundedAt HYP F)) :
    (OnCone (FirstJump.Internal.AboveJump F) ∧ FirstJump.Internal.Cofinal (FirstJump.Internal.Shared F)) ∨
      ∃ K, ∃ k : Full K, OnCone (BoundedAt (Upper K) F) ∧
        OnCone (fun x => ¬FirstJump.Internal.AboveJump F x) ∧
        (ProjectedBranch F k ∨ (OrderPieces F k ∧ ∃ E i u β Δ, Data F k E i u β Δ)) := by
  rcases through_pieces ad dc a g b with r|⟨K,k,c,f,l⟩
  · exact .inl r
  exact .inr ⟨K,k,c,f,l.imp_right fun h => ⟨h,distribution h.1 ad dc a g⟩⟩

end MartinLR.Distribution
