import EssentialRows1636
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
namespace OneCircle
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
variable {L : Dual G H}

variable (L : Dual G H) (s : V.AtMost G.carrier V.omega)
include s in
theorem measurable (l : Law P₂) :
    BorelSet (P₂.array s L.E.carrier) (Rational.Character L.E) := by
  intro Z A x a h
  let v (i : Point G) (z) := L.E.get (x z) i.v
  have j (i) : Sample P₂ Z A (v i) := Law.read (P₂.project _ _ a h i.mem)
  let e (i k : Point G) (t) := v (i*k) t = v i t * v k t
  have p : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i k : 𝒳 → Point G} {t},
      DG 𝒞 i → DG 𝒞 k → DF 𝒞 t → DP 𝒞 (fun z => e (i z) (k z) (t z)) :=
    fun i k t => IU16410.DP.eqG (L.E.df (h.dg t) (i.mul k).val)
      ((L.E.df (h.dg t) i.val).mul (L.E.df (h.dg t) k.val))
  refine Palette.all_points (ρ:=fun i t => ∀ k, e i k t) a s ?_ (fun i => ?_)
  · intro _ _ _ _ i t
    apply IU16410.DP.allG
    exact p i.up (DG.read (DF.here _)) t.up
  exact Palette.all_points (ρ:=e i) a s (fun k t => p (DG.const _ _) k t)
    (fun k => Palette.eq_point a (j _) (l.mul a (j _) (j _)))

include s in
theorem present (P₁ : Presentation V G.carrier) (l : Law P₂) :
    ∃ Q : Presentation V L.H.carrier, Law Q ∧ L.eval.Borel Q P₁ P₂ := by
  obtain ⟨Q,u,e⟩ := TorsionPairs.induced (Palette.array_law L.E s l) (measurable L s l) L.r
  refine ⟨Q,u,?_⟩
  intro Z A x y a m n
  have t := e.mp m
  have r := Palette.switch (δ:=fun i z => V.ev (L.r.val (x z)).v i) a s n
    (fun i z => (t.1 z).ev i) (fun _ b => P₂.project _ _ a t b)
  exact Law.read r
end OneCircle
end Interval
end IU1636.Relative
