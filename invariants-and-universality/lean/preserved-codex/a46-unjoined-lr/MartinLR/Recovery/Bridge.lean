import MartinLR.Recovery.Producer
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Chart FirstJump
open Reading Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
variable {F : Real M → M.obj} {E : Real M}
variable {H : Real M → Prop} {o : AddressOrder M}
variable {g β C τ μ : Real M → Real M}

structure ProjectionData (F : Real M → M.obj) (o : AddressOrder M) (H : Real M → Prop)
    (E : Real M) (i : N M) (g β C τ μ : Real M → Real M) : Prop where
  source : Producer F o H E i g β C τ μ
  chart : ∀ x, Chart.record (tables C x) = C x
  family : ∀ x, Majorants.Internal.Family E lev (β x) (tables C x)
  analytic : ∀ x, Majorants.Internal.Conclusion E lev (β x) (tables C x)
  internal : Majorants.Internal.L2.Graph (tables C)
  continuous : Majorants.Internal.L2.Continuous (tables C)
  grid : Coding.Internal.Majorant (Majorants.Internal.L2.grid (tables C) (chartRow i))

theorem shifted_majorants (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (growth : OnCone (Raises F)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness F y m (evenPart m))) :
    ∃ H E i g β C τ μ, ProjectionData F o H E i g β C τ μ := by
  obtain ⟨H,E,i,g,β,C,τ,μ,p⟩ := produce ad dc f growth o c
  have h (x : Real M) := bracket_family (p.decode x).2.1
  have j (x : Real M) : Majorants.Internal.Family E lev (β x) (tables C x) := (h x).1
  have a (x : Real M) : Chart.record (tables C x) = C x := (h x).2
  have d : Majorants.Internal.L2.Graph (tables C) := by
    intro Γ A x l
    exact bracketTableD (x:=fun z => C (x z)) (p.charts.graph l)
  have t : Majorants.Internal.L2.Continuous (tables C) := by
    intro y l
    obtain ⟨k,w⟩ := p.continuous y l
    refine ⟨k,fun x v => ?_⟩
    rw [a,a]
    exact (w x (fun i q => (v i q).symm)).2
  exact ⟨H,E,i,g,β,C,τ,μ,p,a,j,fun x =>
    (Majorants.Internal.major_open ad (lev_in M) p.events.trim).2.2.2 _ _ (j x),d,t,
    Majorants.Internal.L2.grid_majorant ad d t (chartRow_in i) (lev_chartRow i) j⟩

theorem shifted_majorants_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (growth : OnCone (Raises (pull M G))) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness (pull M G) y m (evenPart m))) :
    ∃ H E i g β C τ μ, ProjectionData (pull M G) o H E i g β C τ μ :=
  shifted_majorants ad dc (pull_degree f) growth o c

namespace ProjectionData
variable (h : ProjectionData F o H E i g β C τ μ)
include h

theorem exact_event (x : Real M) {a : Real M}
    (q : ProjectedRow (β x) (C x) (μ x) (evenPart (μ x)) r (lo i) (conditioned (hi i) s)) :
    Majorants.Internal.Event E (β x) (C x) (chartRow i (S n)) (join (μ x) a) s ↔
      level (join (present (β x) (C x) (conditioned (hi i) s)) (μ x)) (hi (lo i)) n a := by
  rw [←h.chart x] at q ⊢
  exact (h.source.events.event (h.family x).valid).trans
    ((successful_row _ _ _ _ _ _ _).trans
      (raw_exact (coordinates (h.family x).valid) q.1 (q.2 n).2.2))

theorem fair (x : Real M) :
    ∃ r U k, F (g x) = IU823FO.degree r ∧
      (∀ s, ¬OpenAt U 0 (conditioned (hi i) s) →
        ProjectedRow (β x) (C x) (μ x) (evenPart (μ x)) r (lo i) (conditioned (hi i) s)) ∧
      ∀ n, plus (stretch (times (hundred M) (size
          (fun s => stage U 0 (plus (lo (hi i)) n) (conditioned (hi i) s)) n)) k) (pow n) ≤
        stretch (pow n) k := by
  obtain ⟨r,g,c⟩ := h.source.condition x
  obtain ⟨U,k,a,t⟩ := c.2.2.fair
  exact ⟨r,U,k,g,a,t⟩

theorem clock :
    Coding.Internal.Clock (Coding.Internal.plan (Majorants.Internal.L2.grid (tables C) (chartRow i))) :=
  (Coding.Internal.coding h.grid).1

theorem degree :
    ∃ b : Real M, ∀ x, TLe b x → ∀ R,
      IU823FO.degree (Coding.Internal.v
        (Coding.Internal.plan (Majorants.Internal.L2.grid (tables C) (chartRow i))) x R) =
      IU823FO.degree (join x R) :=
  (Coding.Internal.coding h.grid).2.1

end ProjectionData
end MartinLR.Recovery
