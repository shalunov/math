import FoldHom1636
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
namespace Fold
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Cyclic
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}
variable {B' : Sparse.Sum G I}
variable {R' : Presentation V B'.H.carrier} {u : V.obj → Point B'.H}
variable {c' : Cover Q' Z A} {op' : Operator B'}
variable {N' : Sparse.Sum H I} {W' : Presentation V N'.H.carrier} {T' : Presentation V H.carrier}
variable {φ ψ' : V.obj → Point G → Point H}

variable (o' : Operator N')
variable {Φ : V.obj → V.obj → Point G → Point H}

def Varying (Φ : V.obj → V.obj → Point G → Point H) :=
  ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {t i : 𝒳 → V.obj} {b : 𝒳 → Point G},
    DF 𝒞 t → DF 𝒞 i → DG 𝒞 b → DG 𝒞 (fun z => Φ (t z) (i z) (b z))

theorem Varying.fixed (h : Varying Φ) (t) : Coefficients (Φ t) :=
  fun i v => h (DF.const _ t) i v

theorem map_sample (a : Family V Z A) (b : Layout Q' P'' G.id R')
    (c : Layout Q' T' H.id W') (x : Sample R' Z A u) (d : Varying Φ)
    (p : ∀ t, V.mem t Z → Preserves I (Φ t))
    (m : ∀ {β : V.obj → V.obj} {v : V.obj → Point G}, Q'.Plot Z A β → Sample P'' Z A v →
      Sample T' Z A (fun t => Φ t (β t) (v t))) :
    Sample W' Z A (fun t => route B' N' (Φ t) (u t)) := by
  obtain ⟨w,s⟩ := b.support a x
  have f : InternalFn V (fun t => (route B' N' (Φ t) (u t)).v) :=
    by intro _ _ z t; exact (routeD B' N' (Φ:=fun j => Φ (z j)) (fun _ => d.fixed _) (x.dg t)
        (fun i v => d t.up.up i v)).val
  refine c.from_cover a f (fun _ _ => Point.mem _) w ?_ ?_
  · intro t h i g n
    apply s t h i g
    apply (B'.nonzero g _).mpr
    intro k
    apply (N'.nonzero g _).mp n
    rw [route_get _ _ (d.fixed _) (p t h) _ g,k,neutral (p _ h) g]
  intro β e
  have l := m e (b.at_plot B' a x e)
  refine plot_congr _ l (fun t => (f t).ev (e.1 t)) ?_
  intro t h
  dsimp only
  rw [←N'.at_val (e.2.1 _ h),route_get _ _ (d.fixed _) (p t h) _ (e.2.1 _ h)]

theorem evaluate (a : Family V Z A) (b : Layout Q' P'' G.id R')
    (c : Layout Q' T' H.id W') (k : Law T') (x : Sample R' Z A u) (d : Varying Φ)
    (p : ∀ t, V.mem t Z → Preserves I (Φ t))
    (m : ∀ {β : V.obj → V.obj} {v : V.obj → Point G}, Q'.Plot Z A β → Sample P'' Z A v →
      Sample T' Z A (fun t => Φ t (β t) (v t))) :
    Sample T' Z A (fun t => apply B' o' (Φ t) (u t)) :=
  o'.measurable k c a (map_sample a b c x d p m)
end Fold
end Interval
end IU1636.Relative
