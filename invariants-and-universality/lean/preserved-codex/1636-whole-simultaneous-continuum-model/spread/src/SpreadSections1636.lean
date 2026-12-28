import SpreadMeasurable1636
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
namespace Spread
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
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
variable {A₀ : Restriction (Tor (G:=L.H)) H} {B : Presentation V H.carrier}
variable {w : Bilinear G G D} {p q : Point H}
open Stitch (Late)
open TorsionPairs (killed killed_later)
open AdicTor (depth depthD enough later divides)
open AdicTor (Base)
open Rational (Dual)
open Resolution (Cover)
variable {E : Cover V} {S : Base F} {Y : Dual E.K S.H}
open Resolution (Integers)
open Heisenberg (powers_measurable)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {Q : Cosets.Quot (Tor (G:=G)) H}

structure Sections (S : Base F) (E : Cover V) where
  T : FamilyHom S.L.H E.F S.L.H
  regular : ∀ y, Regular S.L.Q S.L.Q (fun x => (T.hom x).val y)
  kernel : ∀ x y, Tor ((T.hom x).val (E.r.val y))
  mark : ∀ x, Tor (x * ((T.hom x).val (E.q.sectionAt E.L.mark))⁻¹)

theorem sections (S : Base F) (E : Cover V) : Nonempty (Sections S E) := by
  obtain ⟨Z⟩ := Resolution.integers V
  obtain ⟨B⟩ := direct_sum Z.swap E.L.H.carrier
  obtain ⟨p,k⟩ := Resolution.free Z B E.L.swap (φ:=Point.read E.L.H) (fun i => (DG.read i).val)
  let q : Cosets.Quot (fun x => p.val x = 1) E.L.H :=
    ⟨p,fun y => B.atom y.v Z.gen,fun y => B.atomD y.val (DG.const _ _),
      fun y => (k _ y.mem).trans (Point.read_v y),fun _ => Iff.rfl⟩
  obtain ⟨f,a⟩ := E.lift B.abelian q E.q.toArrow
  obtain ⟨m⟩ := fractions E.L
  obtain ⟨s⟩ := AdicRoot.stages S.L S.d
  obtain ⟨T,t⟩ := parameters Z B S.L.swap
    (fun x i => decode E.L S s m x (Point.read E.L.H i))
    (fun x i => decodeD E.L S s m x (DG.read i))
  obtain ⟨H,r,h,_,c⟩ := Rational.quotient S.L.swap
  let U : FamilyHom S.L.H E.F S.L.H :=
    ⟨fun x => Summands.compose f (T.hom x),fun x y => T.df x (f.df y)⟩
  have j (x : Point S.L.H) : ∃ u : Arrow E.L.H H, u.val E.L.mark = r.val x ∧
      ∀ y, r.val ((U.hom x).val y) = u.val (E.q.val y) := by
    obtain ⟨u,e⟩ := exists_scale E.L h (quotient_div S s r) (r.val x)
    have v := Resolution.unique Z B (Summands.compose (T.hom x) r.toArrow)
      (Summands.compose p u) (by
        intro i b
        change r.val ((T.hom x).val _) = u.val (p.val _)
        rw [t _ _ b,k _ b]
        exact decode_eq E.L S s m x r h c u e _)
    refine ⟨u,e,fun y => ?_⟩
    exact (v (f.val y)).trans (congrArg u.val (a y))
  refine ⟨⟨U,?_,?_,?_⟩⟩
  · intro y _ _ _ oa ob
    refine on_word Z B T S.L.law ?_ (f.val y) oa ob
    intro i b
    simp only [t _ _ b]
    exact fun a h => decode_plot E.L S s m _ a h
  · intro x y
    obtain ⟨u,_,v⟩ := j x
    rw [←r.kernel,v,E.back,u.one]
  intro x
  obtain ⟨u,e,v⟩ := j x
  rw [←r.eq_iff,v,E.q.back,e]

end Spread
end Interval
end IU1636.Relative
