import AdicWordGraph1636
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
namespace AdicWord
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
open Resolution (Integers)
open Heisenberg (powers_measurable Twist null col both)
open Rational (span span_group)
open Summands (compose)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {P : Presentation V I} {Q : Presentation V Z'.G.carrier}
  {N : Presentation V W.H.carrier}

namespace Graph
variable {s : Assignment P P₁} (D : Graph L' s)

theorem lines_borel : Heisenberg.BorelSet D.R D.line := by
  intro Z A x a h
  refine (D.R.equal_plot a (D.joint_plot a (D.cut_plot a h)) h).congr ?_
  intro t _
  exact Iff.trans ⟨Point.ext,congrArg Point.v⟩ (D.in_line _).symm

theorem borel : Heisenberg.BorelSet D.R D.valid := by
  intro Z A x a h
  have u := a.some (L₀:=fun i t => D.line (power (x t) (N.read V i).next))
    (V.refl_bound V.omega)
    (fun i t => D.lines.1 (internal_power (h.dg t) (DN.read i).next))
    (fun _ _ => D.lines_borel a (powers_measurable D.law.law a h _))
  apply u.congr
  intro t _
  constructor
  · rintro ⟨i,_,b⟩
    exact ⟨_,N.pos (N.next_ne _),b⟩
  rintro ⟨n,b,v⟩
  obtain ⟨i,rfl⟩ := n.pred.resolve_left b.ne'
  exact ⟨_,i.nat,by rwa [N.read_val]⟩

theorem letter (i : V.obj) (h : V.mem i I) :
    D.valid (D.U.pair (D.T.rat.atom i L'.mark) (s.val i)) := by
  refine ⟨1,zero_lt_one,?_⟩
  rw [first]
  refine ⟨D.T.int.atom i D.T.Z.gen,True.intro,?_⟩
  change D.U.pair (D.T.inc.val _) (D.eval.val _) = _
  rw [D.T.axis,D.mark _ h]

theorem pure (x : Point G) : D.valid (D.U.pair 1 x) ↔ Tor x := by
  have p (n : V.N) : power (D.U.pair 1 x) n = D.U.pair 1 (power x n) := by
    apply Heisenberg.projections D.U
    · rw [Arrow.pow,Heisenberg.row_eq,Heisenberg.row_eq,unit]
    rw [Arrow.pow,Heisenberg.col_eq,Heisenberg.col_eq]
  constructor
  · rintro ⟨n,b,z,_,e⟩
    rw [p] at e
    change D.U.pair (D.T.inc.val z) (D.eval.val z) = _ at e
    obtain ⟨k,t⟩ := D.U.same.mp e
    have f : z=1 := (D.T.back z).symm.trans ((congrArg D.T.cut
      (k.trans D.T.inc.one.symm)).trans (D.T.back 1))
    exact ⟨n,b,t.symm.trans (by rw [f,D.eval.one])⟩
  rintro ⟨n,h,k⟩
  exact ⟨n,h,by rw [p,k,D.U.identity];exact D.lines.one⟩
end Graph

end AdicWord
end Interval
end IU1636.Relative
