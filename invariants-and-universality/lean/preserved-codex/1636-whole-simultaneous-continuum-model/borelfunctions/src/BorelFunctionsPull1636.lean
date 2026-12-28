import BorelFunctionsPlots1636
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
namespace BorelFunctions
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
variable {C₂ : Cube D X} {t' : Point C₂.H}

theorem transport (a : Family V Z A) (p : P'.Plot Z A α) (d : InternalFn V β)
    (b : ∀ x, V.mem x X → V.mem (β x) Y)
    (h : ∀ C, Sigma V X C → Signal V X C P'.K P'.put → Signal V X C Q'.K (fun x => Q'.put (β x))) :
    Q'.Plot Z A (fun t => β (α t)) := by
  obtain ⟨C,c⟩ := pulled Z A X p.1
  have s := pulled_sigma p.1 a p.2.1 c
  have u : Signal V X C P'.K P'.put := by
    intro i e
    obtain ⟨U,j⟩ := V.defineSet X (fun x => V.mem i (P'.put x))
      (DP.mem (DF.const _ _) (P'.encode (DF.input _)))
    refine ⟨U,(c U).mpr ⟨(V.laws.power_spec _ _).mpr (fun _ r => ((j _).mp r).1),
      (p.2.2 i e).congr (fun t r => ?_)⟩,fun _ r => ?_⟩
    · rw [j,and_iff_right (p.2.1 _ r)]
    rw [j,and_iff_right r]
  refine ⟨fun t => d (p.1 t),fun _ e => b _ (p.2.1 _ e),?_⟩
  intro i v
  obtain ⟨U,j,k⟩ := h C (sigma.mpr (Discrete.family s)) u i v
  exact ((c _).mp j).2.congr (fun _ e => k _ (p.2.1 _ e))

theorem eval (a : Family V Z A) (p : P'.Plot Z A α) (h : Good P' p' C₂ t') :
    Sample p' Z A (fun z => C₂.get t' (α z)) :=
  transport (β:=fun i => (C₂.get t' i).v) a p (fun i => (C₂.df (DG.const _ _) i).val)
    (fun _ _ => Point.mem _) h

theorem base (P : Presentation V X) (_a : Family V X A)
    (h : Signal V X A P.K P.put) : P.Plot X A id :=
  ⟨fun t => t,fun _ b => b,h⟩

theorem group (P : Presentation V X) (l : Law p') (C₂ : Cube D X) :
    Cyclic.Group (Good P p' C₂) := by
  refine ⟨goodD,?_,?_,?_⟩
  · intro A a _
    exact (p'.const (sigma.mp a) D.unit_mem).2.2.congr (fun _ b => by rw [C₂.one b];rfl)
  · intro x y k h A a u
    have p := base P (sigma.mp a) u
    exact (l.mul (sigma.mp a) (eval (sigma.mp a) p k) (eval (sigma.mp a) p h)).2.2.congr
      (fun _ b => by dsimp only [id];rw [C₂.times b])
  intro x h A a u
  have p := base P (sigma.mp a) u
  exact (l.inv (sigma.mp a) (eval (sigma.mp a) p h)).2.2.congr
    (fun _ b => by dsimp only [id];rw [C₂.inverse b])
end BorelFunctions
end Interval
end IU1636.Relative
