import PaletteSwitch1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Palette
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier} {P₃ : Presentation V D'.carrier}
variable {φ : V.obj → Point G} {ψ' : V.obj → Point H}

theorem array_law (C' : Cube G I) (s : V.AtMost I V.omega) (l : Law P₁) :
    Law (P₁.array s C'.carrier) := by
  let P := P₁.array s C'.carrier
  have entry {Z A} {u : V.obj → Point C'.H} (a : Family V Z A)
      (h : Sample P Z A u) (i) (b : V.mem i I) :
      Sample P₁ Z A (fun t => C'.get (u t) i) :=
    plot_congr _ (P₁.project s C'.carrier a h b) (β:=fun t => (C'.get (u t) i).v)
      (fun t => (C'.df (h.dg t) (DF.const _ i)).val) (fun _ _ => (point_v (C'.map _) b).symm)
  constructor
  · intro Z A x y a f g
    have d : InternalFn V (fun t => (x t * y t).v) := fun t => ((f.dg t).mul (g.dg t)).val
    apply P₁.assemble _ _ d (fun _ _ => C'.map _)
    intro i b
    have e := l.mul a (entry a f i b) (entry a g i b)
    refine plot_congr _ e (fun t => (d t).ev (DF.const _ _)) ?_
    intro t _
    dsimp only
    rw [←C'.times b]
    exact point_v (C'.map _) b
  intro Z A x a f
  have d : InternalFn V (fun t => ((x t)⁻¹).v) := fun t => (f.dg t).inv.val
  apply P₁.assemble _ _ d (fun _ _ => C'.map _)
  intro i b
  have e := l.inv a (entry a f i b)
  refine plot_congr _ e (fun t => (d t).ev (DF.const _ _)) ?_
  intro t _
  dsimp only
  rw [←C'.inverse b]
  exact point_v (C'.map _) b

theorem divisible_output (V : ZFCModel.{0}) :
    ∃ (D : GroupCode V) (P : Presentation V D.carrier), Abelian D ∧ Divisible D ∧ Law P ∧
    ∀ G : GroupCode V, Abelian G → V.AtMost G.carrier (V.power V.omega) → ∃ f, IU16410.Embedding G D f := by
  obtain ⟨T⟩ := circle V
  obtain ⟨N⟩ := tree V
  obtain ⟨C⟩ := Exponents.cube T.swap N.nodes
  obtain ⟨P⟩ := present T.count T.G.unit_mem
  exact ⟨_,_,C.swap,C.divisible T.divisible,array_law C N.small (law T.count P),
    fun _ a b => C.embed a b⟩
end Palette
end Interval
end IU1636.Relative
