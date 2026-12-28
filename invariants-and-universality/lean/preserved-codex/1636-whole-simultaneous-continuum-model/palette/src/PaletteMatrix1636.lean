import PaletteCodes1636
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
variable {m' : Matrix I J G H D'} {M' : Matrix (Tag V) (Tag V) G H D'}

theorem universal (d : Displays V) (P₁ : Presentation V G.carrier) (P₂ : Presentation V H.carrier)
    (p : V.AtMost G.carrier V.omega) (q : V.AtMost H.carrier V.omega) (l : Law P₃) :
    ∃ M : Matrix (Tag V) (Tag V) G H D',
      M.Borel (Charts.tags V) (Charts.tags V) P₁ P₂ P₃ ∧ Universal M := by
  obtain ⟨X,s⟩ := V.map_space (Inputs G H) D'.carrier
  obtain ⟨x,u⟩ := inhabit s
  let W := P₃.array (count p q) s
  let P := Charts.restrict W (good p q s l) u
  obtain ⟨δ,k⟩ := Charts.decoder d P
  have valid (i j) (b : V.mem i (Tag V)) (c : V.mem j (Tag V)) : Linear G H D' (δ i j) :=
    ((member s).mp (k.typed i j b c)).2
  let M : Matrix (Tag V) (Tag V) G H D' :=
    ⟨fun i j => atCell D' (δ i j),fun i j h g => cellD _ (k.df i j) h g,
      fun i a j b => (valid i j a b).1,fun i a j b => (valid i j a b).2⟩
  refine ⟨M,?_,?_⟩
  · intro Z A i j g h a b c w z
    have e := k.measurable a b c
    have t : W.Plot Z A (fun t => δ (i t) (j t)) :=
      ⟨e.1,fun _ y => (s _).mpr ((member s).mp (e.2.1 _ y)).1,e.2.2⟩
    exact variable_cell (b₁:=p) (b₂:=q) (space:=s) a t w z
  intro I a m
  obtain ⟨f,b,c,w⟩ := k.read I a (row m) (rowD _) (fun i j e g => rowMem s e g)
  refine ⟨f,b,c,?_⟩
  intro i e j g x y
  change atCell D' (δ _ _) x y = _
  rw [w i j e g,rowAt]
end Palette
end Interval
end IU1636.Relative
