import SignsOperator1636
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
namespace Signs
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}

def Observable (P : Presentation V G.carrier) (Z A f : V.obj) :=
  Signal V Z A P.K (fun t => P.put (Point.read G (V.ev f t)).v)

theorem obsD {f : 𝒳 → V.obj} (h : DF 𝒞 f) : DP 𝒞 (fun t => Observable P₁ Z A (f t)) :=
  Fold.signalD _ _ _ (P₁.encode (DG.read (h.up.up.up.ev (DF.here _))).val)

theorem observe {φ : Point G → Point D} (d : Internal φ)
    (e : ∀ f, Observable P₁ Z A f →
      Signal V Z A R.K (fun t => R.put (φ (Point.read G (V.ev f t))).v))
    {x : V.obj → Point G} (h : Sample P₁ Z A x) :
    Sample R Z A (fun t => φ (x t)) := by
  obtain ⟨f,m,s⟩ := V.func Z G.carrier (fun t => (x t).v)
    (h.dg (DF.input V)).val (fun _ _ => Point.mem _)
  have b (t) (u : V.mem t Z) : Point.read G (V.ev f t) = x t := by rw [s _ u,Point.read_v]
  refine ⟨fun a => (d (h.dg a)).val,fun _ _ => Point.mem _,?_⟩
  exact (e f (h.2.2.congr (fun t u => by rw [b _ u]))).congr (fun t u => by rw [b _ u])

namespace Operator
variable (W : Operator C B)
theorem borel {φ : Point C.H → Point D} (d : Internal φ) (l : Law R)
    (f : Regular (chart C P₁) R φ) (n : V.N) : Regular (chart C P₁) R (W.alt φ n) := by
  intro Z A x a h
  let E (m : V.N) := ∀ g, Observable (chart C P₁) Z A g →
      Signal V Z A R.K (fun t => R.put (W.alt φ m (Point.read C.H (V.ev g t))).v)
  have b (g) (r : Observable (chart C P₁) Z A g) :
      Sample (chart C P₁) Z A (fun t => Point.read C.H (V.ev g t)) :=
    ⟨fun i => (DG.read ((DF.const _ _).ev i)).val,fun _ _ => Point.mem _,r⟩
  refine observe (φ:=W.alt φ n) (W.internal _ _) ?_ h
  refine N.ind (P:=E) ?_ ?_ ?_ n
  · unfold E alt
    apply DP.every
    apply DP.imp (obsD (DF.here _))
    apply Fold.signalD
    exact R.encode (W.df (DF.const _ _) (DN.read (DF.input V).up.up.up.up)
      (DG.read (DF.here3.ev (DF.here _)))).val
  · intro g r
    rw [W.start d]
    exact (f a (b g r)).2.2
  intro k ih g r
  rw [W.step d]
  have u {x : V.obj → Point C.H} (m : Sample (chart C P₁) Z A x) :
      Sample R Z A (fun t => W.alt φ k (x t)) :=
    observe (φ:=W.alt φ k) (W.internal _ _) ih m
  have w (i : V.N) (_ : i < k) : Sample R Z A (fun t => atN B
      (terms C B (W.stage (save φ) k) k (Point.read C.H (V.ev g t))) i) := by
    simp only [at_term C B _ (W.internal (save φ) k)]
    exact u (swap_plot C i k a (b g r))
  exact (l.mul a (u (b g r)) (l.inv a (accum_plot B l a
    (fun i => (termsD C B _ (W.internal (save φ) k) ((b g r).dg i) (DN.const _ _)).val) w))).2.2
end Operator

end Signs
end Interval
end IU1636.Relative
