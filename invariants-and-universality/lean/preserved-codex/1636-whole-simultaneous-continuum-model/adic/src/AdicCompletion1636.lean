import AdicNormalize1636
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
namespace Adic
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
variable {F : Factorial V} {B : Sparse.Sum G I} {P : Presentation V I}
  {Q : Presentation V B.H.carrier} {C : Cube G V.omega} {W : Presentation V C.H.carrier}
open Heisenberg (BorelSet)
variable {r : Restriction (Threads F C) H}

structure Completion (F : Factorial V) (P : Presentation V G.carrier) where
  C : Cube G V.omega
  T : GroupCode V
  r : Restriction (Threads F C) T
  H : GroupCode V
  q : Cosets.Quot (Kernel r) H
  R : Presentation V T.carrier
  induced : ∀ {Z A} {x : V.obj → Point T},
    Sample R Z A x ↔ Sample (chart C P) Z A (fun t => r.val (x t))
  Q : Presentation V H.carrier
  law : Law Q
  cast : Regular R Q q.val
  read : Regular Q R q.sectionAt

theorem completion (F : Factorial V) (d : Data P₁) :
    Nonempty (Completion F P₁) := by
  obtain ⟨C⟩ := Exponents.cube d.abelian V.omega
  obtain ⟨T,⟨r⟩⟩ := Cosets.restrict (threads F C d.abelian)
  obtain ⟨R,l,e⟩ := TorsionPairs.induced (Palette.array_law C (V.refl_bound _) d.law)
    (borel d) r
  have u : Regular R R (normalize d r) := by
    intro Z A x a b
    apply e.mpr
    apply samples (fun t => (r.df (normalizeD d r (b.dg t))).val)
    intro n
    simp only [at_norm]
    exact d.cut_plot (F.val n) a (entry a (e.mp b) n)
  obtain ⟨H,_,⟨q⟩⟩ := (kernel r d.abelian).quotient
  let p : Cosets.Quot (Kernel r) H :=
    ⟨q.toArrow,fun y => normalize d r (q.sectionAt y),
      fun y => normalizeD d r (q.lift_df y),
      fun y => (quotient_norm d r q _).symm.trans (q.back y),q.kernel⟩
  have k : Regular R R (fun x => p.sectionAt (p.val x)) := by
    intro Z A x a b
    change Sample R Z A (fun t => normalize d r (q.sectionAt (q.val (x t))))
    simp only [unique_norm d r q _ _ (q.back _)]
    exact u a b
  obtain ⟨Q,j,v,w⟩ := Normalized.chart p l k
  exact ⟨⟨C,T,r,H,p,R,fun {_ _ _} => e,Q,j,fun a b => v a b,fun a b => w a b⟩⟩

theorem sparse_completion (F : Factorial V) (B : Sparse.Sum G I) (P : Presentation V I)
    (g : Abelian G) (c : V.AtMost G.carrier V.omega) :
    ∃ Q : Presentation V B.H.carrier, Nonempty (Data (G:=B.H) Q) ∧
      Nonempty (Completion (G:=B.H) F Q) := by
  obtain ⟨Q,⟨d⟩⟩ := sparse_chart B P g c
  exact ⟨Q,⟨d⟩,completion F d⟩

end Adic
end Interval
end IU1636.Relative
