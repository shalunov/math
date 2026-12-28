import PaletteTest1636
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
variable {b₁ : V.AtMost G.carrier V.omega} {b₂ : V.AtMost H.carrier V.omega}
variable {space : ∀ f, V.mem f X ↔ V.Map f (Inputs G H) D'.carrier}

open IU16410.Construct (sep sep_iff)
def PaletteSpace (G H D : GroupCode V) (X : V.obj) :=
  sep V X (Linear G H D)

theorem member (s : ∀ f, V.mem f X ↔ V.Map f (Inputs G H) D'.carrier) :
    V.mem f (PaletteSpace G H D' X) ↔ V.Map f (Inputs G H) D'.carrier ∧ Linear G H D' f :=
  (sep_iff (linearD _ _ _) _).trans (and_congr (s _) Iff.rfl)

theorem good (b₁ : V.AtMost G.carrier V.omega) (b₂ : V.AtMost H.carrier V.omega)
    (space : ∀ f, V.mem f X ↔ V.Map f (Inputs G H) D'.carrier) (l : Law P₃) :
    acceptable (P₃.array (count b₁ b₂) space) (PaletteSpace G H D' X) := by
  refine ⟨fun _ h => ((sep_iff (linearD G H D') _).mp h).1,?_⟩
  intro Z A α a g
  apply (measurable (b₁:=b₁) (b₂:=b₂) a l g).congr
  exact fun _ h => ((sep_iff (linearD G H D') _).trans (and_iff_right (g.2.1 _ h))).symm

theorem inhabit (s : ∀ f, V.mem f X ↔ V.Map f (Inputs G H) D'.carrier) :
    ∃ f, V.mem f (PaletteSpace G H D' X) := by
  obtain ⟨f,m,w⟩ := V.func (Inputs G H) D'.carrier (fun _ => D'.id)
    (DF.const _ _) (fun _ _ => D'.unit_mem)
  have e (x : Point G) (y : Point H) : atCell D' f x y = 1 := by
    rw [atCell,w _ (pair_mem x.mem y.mem)]
    exact Point.read_v 1
  refine ⟨f,(member s).mpr ⟨m,?_,?_⟩⟩
  all_goals intros;rw [e,e,e,one_mul]

theorem variable_cell (a : Family V Z A) (g : (P₃.array (count b₁ b₂) space).Plot Z A α)
    (u : Sample P₁ Z A φ) (v : Sample P₂ Z A ψ') :
    Sample P₃ Z A (fun t => atCell D' (α t) (φ t) (ψ' t)) := by
  have s := ordered _ _ a u v
  have r := switch (δ:=fun p t => V.ev (α t) p) a (count b₁ b₂) s
    (fun p t => (g.1 t).ev p) (fun _ h => P₃.project _ _ a g h)
  exact Law.read r
end Palette
end Interval
end IU1636.Relative
