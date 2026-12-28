import RationalQuotient1636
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
namespace Rational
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

def Axis (x : Point G) := span (Plus (fun y => y=1) x)

theorem axis_count (a : Abelian G) (c : Clear G) (x : Point G)
    (r : Restriction (Axis x) H) : V.AtMost H.carrier V.omega := by
  let B := cross V V.omega V.omega
  let Z := cross V V.omega B
  have z : V.AtMost Z V.omega := product_low (cross_spec V _ _) (omegaInf V) (V.refl_bound _)
    (product_low (cross_spec V _ _) (omegaInf V) (V.refl_bound _) (V.refl_bound _))
  let R (f j : V.obj) := 0 < topN V j ∧
    power (r.val (Point.read H f)) (topN V j) *
      delta x (topN V (π₁ V j)) (lowN V (π₁ V j)) = 1
  obtain ⟨_,m⟩ := V.defineRel H.carrier Z R (by
    apply DP.both (DP.ltN (DN.const _ _) (topD (DF.here _)))
    apply IU16410.DP.eqG _ (DG.const _ _)
    apply DG.mul (internal_power (r.df (DG.read DF.here1)) (topD (DF.here _)))
    exact (internal_power (DG.const _ _) (topD (fieldDF _ true (DF.here _)))).mul
      (internal_power (DG.const _ _) (lowD (fieldDF _ true (DF.here _)))).inv)
  apply IU16410.ZFCModel.trans _ z
  apply disjoint_codes m
  · intro f u
    let v : Point H := ⟨f,u⟩
    obtain ⟨n,p,i,j,h⟩ := r.mem v
    refine ⟨_,pair_mem n.nat (pair_mem i.nat j.nat),?_⟩
    change R v.v _
    simp only [R,topN,lowN,π₀_pair,π₁_pair,N.read_val,Point.read_v]
    exact ⟨p,h⟩
  intro f g j u v _ e t
  have h := r.inj (cancel a c e.1 (mul_right_cancel (e.2.trans t.2.symm)))
  change Point.read H (Point.v ⟨f,u⟩) = Point.read H (Point.v ⟨g,v⟩) at h
  rw [Point.read_v,Point.read_v] at h
  exact congrArg Point.v h

structure Line (V : ZFCModel.{0}) where
  H : GroupCode V
  swap : Abelian H
  clear : Clear H
  div : Divisible H
  count : V.AtMost H.carrier V.omega
  mark : Point H
  ne : mark ≠ 1
  spans : ∀ y : Point H, Axis mark y

theorem line (V : ZFCModel.{0}) : Nonempty (Line V) := by
  obtain ⟨G,a,c,d,x,t⟩ := nonzero V
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict (span_group a (plus_group a (trivial G) x))
  have k : Axis x x := ⟨1,zero_lt_one,0,1,by simp [delta]⟩
  let b := Point.read H x.v
  have u : r.val b = x := r.back k
  refine ⟨⟨H,?_,?_,?_,axis_count a c x r,b,?_,?_⟩⟩
  · intro z y
    apply r.inj
    rw [r.times,r.times,a]
  · intro y h
    exact r.inj ((c _ (TorsionPairs.tor_map r.toArrow h)).trans r.toArrow.one.symm)
  · intro n p y
    obtain ⟨z,e⟩ := d n p (r.val y)
    obtain ⟨m,i,j,l,q⟩ := r.mem y
    have h : Axis x z := ⟨_,mul_pos p i,j,l,by rw [Exponents.mul,e];exact q⟩
    exact ⟨Point.read H z.v,r.inj (by rw [r.toArrow.pow,r.back h,e])⟩
  · intro e
    exact t (u.symm.trans ((congrArg r.val e).trans r.toArrow.one))
  intro y
  obtain ⟨n,p,i,j,h⟩ := r.mem y
  refine ⟨_,p,i,j,r.inj ?_⟩
  rw [delta,r.times,r.times,r.toArrow.pow,r.toArrow.pow,r.toArrow.inverse,
    r.toArrow.pow,u,r.toArrow.one]
  exact h
end Rational
end Interval
end IU1636.Relative
