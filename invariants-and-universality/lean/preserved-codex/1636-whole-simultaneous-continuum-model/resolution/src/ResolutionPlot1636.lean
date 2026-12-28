import ResolutionMixed1636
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
namespace Resolution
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
open Rational (Dual)
open BorelFunctions (idArrow)
variable {R₁ : Rational.Line V}
variable {R : Cover V} {x₁ y₁ z₁ : Point R.F} {x₂ y₂ z₂ : Point R.K}
variable {Y' : Dual R.K G} {w : Bilinear G G D}
variable {c : Choice R G} {P₄ : Presentation V Y'.H.carrier}
  {P₅ : Presentation V R.F.carrier} {P₆ : Presentation V R.K.carrier}

namespace Choice
variable (c : Choice R G)

theorem fixed (l : Law P₁) (b : Y'.eval.Borel P₄ P₆ P₁)
    (u : w.Borel P₁ P₁ p') (a : Family V Z A) {s : V.obj → Point G} {y : V.obj → Point Y'.H}
    (h : Sample P₁ Z A s) (m : Sample P₄ Z A y) (x : Point R.F) :
    Sample p' Z A (fun z => c.val Y' w (y z) (s z) x) := by
  refine ⟨fun t => (c.df_val _ _ (m.dg t) (h.dg t) (DG.const _ _)).val,fun _ _ => Point.mem _,?_⟩
  intro j r
  let L (i z : V.obj) := Fits R (s z) x (Point.read R.K i) ∧
    V.mem j (p'.put (w.val (s z) (Y'.eval.val (y z) (Point.read R.K i))).v)
  have v := a.some (L₀:=L) R.count
    (fun i t => (fitsD (h.dg t) (DG.const _ _) (DG.read i)).both
      (DP.mem (DF.const _ _) (p'.encode (w.df (h.dg t) (Y'.eval.df (m.dg t) (DG.read i))).val)))
    (fun i d => a.both (test l a h x (Point.read R.K i))
      ((u a h (b a m (Law.read (P₆.const a d)))).2.2 _ r))
  apply v.congr
  intro t _
  constructor
  · rintro ⟨_,_,k,e⟩
    change V.mem j (p'.put (c.val Y' w (y t) (s t) x).v)
    rw [c.eval Y' w (y t) k]
    exact e
  intro d
  refine ⟨_,(c.get (s t) x).mem,?_⟩
  unfold L
  rw [Point.read_v]
  exact ⟨c.ok _ _,d⟩

theorem plot (l : Law P₁) (b : Y'.eval.Borel P₄ P₆ P₁)
    (u : w.Borel P₁ P₁ p') (a : Family V Z A) {s : V.obj → Point G}
    {y : V.obj → Point Y'.H} {x : V.obj → Point R.F}
    (h : Sample P₁ Z A s) (m : Sample P₄ Z A y) (k : Sample P₅ Z A x) :
    Sample p' Z A (fun z => c.val Y' w (y z) (s z) (x z)) := by
  have e := Palette.switch (δ:=fun i z => (c.val Y' w (y z) (s z) (Point.read R.F i)).v)
    (Q':=p') a R.small k (fun i t => (c.df_val _ _ (m.dg t) (h.dg t) (DG.read i)).val)
    (fun _ _ => c.fixed l b u a h m _)
  simpa only [Sample,Point.read_v] using e
end Choice
end Resolution
end Interval
end IU1636.Relative
