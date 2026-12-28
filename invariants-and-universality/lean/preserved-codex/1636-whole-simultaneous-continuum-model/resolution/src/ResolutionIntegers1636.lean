import BorelFunctionsJoint1636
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

structure Integers (V : ZFCModel.{0}) where
  G : GroupCode V
  count : V.AtMost G.carrier V.omega
  swap : Abelian G
  clear : Clear G
  gen : Point G
  ne : gen ≠ 1
  spans : ∀ x : Point G, Plus (fun y => y=1) gen x

theorem integers (V : ZFCModel.{0}) : Nonempty (Integers V) := by
  obtain ⟨L⟩ := Rational.line V
  obtain ⟨G,⟨r⟩⟩ := Cosets.restrict (plus_group L.swap (trivial L.H) L.mark)
  let b := Point.read G L.mark.v
  have v : r.val b = L.mark := r.back (show Plus (fun y => y=1) L.mark L.mark from
    ⟨0,1,by simp [delta]⟩)
  refine ⟨⟨G,IU16410.ZFCModel.trans (sub_bound r.sub) L.count,?_,?_,b,?_,?_⟩⟩
  · intro x y
    apply r.inj
    rw [r.times,r.times,L.swap]
  · intro y h
    exact r.inj ((L.clear _ (TorsionPairs.tor_map r.toArrow h)).trans r.toArrow.one.symm)
  · intro e
    exact L.ne (v.symm.trans ((congrArg r.val e).trans r.toArrow.one))
  intro y
  obtain ⟨i,j,h⟩ := r.mem y
  refine ⟨i,j,r.inj ?_⟩
  rw [delta,r.times,r.times,r.toArrow.pow,r.toArrow.inverse,r.toArrow.pow,v,r.toArrow.one]
  exact h

namespace Integers
variable (Z : Integers V)
theorem unique (p q : Arrow Z.G D) (k : p.val Z.gen = q.val Z.gen) (x) : p.val x = q.val x := by
  obtain ⟨i,j,u⟩ := Z.spans x
  have e := congrArg p.val u
  have h := congrArg q.val u
  simp only [delta,p.times,p.pow,p.inverse,p.one,k,q.times,q.pow,q.inverse,q.one] at e h
  exact mul_right_cancel (e.trans h.symm)

theorem choose (a : Abelian D) (x : Point D) :
    ∃ p : Arrow Z.G D, p.val Z.gen = x := by
  let R (z : Point Z.G) (y : Point D) := z=1 ∧ y=1
  have d : Formula R := fun v w =>
    (IU16410.DP.eqG v (DG.const _ _)).both (IU16410.DP.eqG w (DG.const _ _))
  have b : Plane R := by
    refine ⟨⟨rfl,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      exact ⟨one_mul _,one_mul _⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨inv_one,inv_one⟩
  have e : Respects R Z.gen x := by
    rintro n _ ⟨h,rfl⟩
    have v : n=0 := Classical.byContradiction fun p => Z.ne (Z.clear _ ⟨_,N.pos p,h⟩)
    rw [v,start]
  have t : ∀ z, Defined (Adjoin R Z.gen x) z := by
    intro z
    obtain ⟨i,j,h⟩ := Z.spans z
    exact ⟨(delta x i j)⁻¹,i,j,h,inv_mul_cancel _⟩
  have r := Adjoin.plane b Z.swap a Z.gen x
  obtain ⟨f,m,h⟩ := r.total (Adjoin.formula d _ _) (Adjoin.single b e) t
  refine ⟨Arrow.ofMap m,?_⟩
  have k := h Z.gen
  rw [ev_map m.1 Z.gen.mem] at k
  change Adjoin R _ _ _ (Point.read D ((Arrow.ofMap m).val Z.gen).v) at k
  rw [Point.read_v] at k
  exact r.equal (Adjoin.single b e) k (Adjoin.new b _ _)
end Integers
end Resolution
end Interval
end IU1636.Relative
