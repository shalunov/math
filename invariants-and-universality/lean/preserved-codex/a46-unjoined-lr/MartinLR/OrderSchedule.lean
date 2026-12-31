import MartinLR.Unpad
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Signed
open Classical Computes
open FirstJump.Coding.Internal
open RR.Internal.Rounding
universe u
variable {M : Model.{u}} {x y z : Real M} {a b d e i j n q w k l m p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f g : Fn M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
open FirstJump.Majorants.Internal.L2 (grid grid_def grid_pair approx_cap dist_of_approx unit Within)
open FirstJump.Internal.Shifted (tables)
open MartinLR.Distribution Hyp
open RR.Internal.Listing.Lottery.Shift
variable {K₀ E : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}

/-- One row per (return program, length, ordering) triple. -/
def orderGrid (Δ : Real M → Real M) := grid (tables Δ) id

theorem order_def (h : Data F v₀ E i u β Δ) : GridDef (orderGrid Δ) :=
  grid_def h.graph (graph_exists (Num.norm (V.root M)))

theorem order_weak (ad : AD M) (h : Data F v₀ E i u β Δ) : Weak (orderGrid Δ) := by
  intro n y z k
  have a := (h.rows.member y).canonical.1
  have b := (h.rows.member z).canonical.1
  obtain ⟨l,t⟩ := grid_pair ad a.valid a.coherent a.cube (tables Δ z)
    b.valid b.coherent b.cube n k
  obtain ⟨m,d⟩ := h.continuous y l
  refine ⟨m,fun x j => ?_⟩
  have c := (h.rows.member x).canonical.1
  obtain ⟨q₀,p⟩ := t c.valid c.coherent c.cube (d x j)
  refine ⟨q₀,fun q w => ?_⟩
  have f := dist_of_approx (Within.sym (p q w))
  rw [unit,power_left,power_left] at f
  exact f

theorem order_majorant (ad : AD M) (h : Data F v₀ E i u β Δ) :
    Majorant (pad (orderGrid Δ)) :=
  pad_majorant (order_def h) (order_weak ad h) fun _ x _ _ _ =>
    approx_cap (h.rows.member x).canonical.1.cube _ _ _ _

theorem order_reader (ad : AD M) (dc : DC M) (d : DegreeMap F) (g : OnCone (Raises F))
    (p : OnCone (Preserves F)) (h : Data F v₀ E i u β Δ) :
    OnCone (fun x => let α := v (schedule (orderGrid Δ)) x
                     Recovery.Reader x α ∧
                     (∀ r, IU823FO.degree (join x r) = IU823FO.degree (α r)) ∧
                     PassageAt F v₀ (β ∘ α) (Δ ∘ α) i x) := by
  obtain ⟨b,l⟩ := reader_cone (clock (pad_def (order_def h)))
  obtain ⟨a,s⟩ := h.rows.passage ad dc d g p
  refine ⟨join a b,fun x y => ?_⟩
  obtain ⟨r,f,z⟩ := l _ ((join_r _ _).trans y)
  exact ⟨r,z,s _ ((join_l _ _).trans y) _ r f z⟩

end MartinLR.Signed
