import TorsionPairsHost1636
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

def Clear (G : GroupCode V) := ∀ x : Point G, Tor x → x = 1

theorem cancel (a : Abelian G) (c : Clear G) (e : 0 < i') (h : power x' i' = power y' i') :
    x'=y' := by
  apply mul_inv_eq_one.mp
  exact c _ ⟨_,e,by rw [prod (a _ _),Exponents.inv,h,mul_inv_cancel]⟩

theorem quotient (g : Abelian G) :
    ∃ (Q : GroupCode V) (_ : Cosets.Quot (Tor (G:=G)) Q),
      Abelian Q ∧ V.AtMost Q.carrier G.carrier ∧ Clear Q := by
  have z : Normal (Tor (G:=G)) := by
    refine ⟨tor g,?_⟩
    intro x y h
    rw [g x y,mul_inv_cancel_right]
    exact h
  obtain ⟨Q,t,⟨q⟩⟩ := z.quotient
  refine ⟨Q,q,?_,t,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := q.onto x
    obtain ⟨y,rfl⟩ := q.onto y
    rw [←q.times,←q.times,g]
  intro x h
  obtain ⟨x,rfl⟩ := q.onto x
  obtain ⟨n,b,k⟩ := h
  rw [←q.toArrow.pow,q.kernel] at k
  obtain ⟨m,l,e⟩ := k
  exact (q.kernel _).mpr ⟨_,mul_pos b l,by rw [Exponents.mul,e]⟩

theorem nonzero (V : ZFCModel.{0}) :
    ∃ G : GroupCode V, Abelian G ∧ Clear G ∧ Divisible G ∧ ∃ x : Point G, x ≠ 1 := by
  obtain ⟨T⟩ := circle V
  obtain ⟨C⟩ := cube T.swap V.omega
  obtain ⟨f,m,u⟩ := T.growing
  let x : Point C.H := ⟨f,(C.carrier _).mpr m⟩
  obtain ⟨H,q,g,_,h⟩ := quotient C.swap
  refine ⟨H,g,h,?_,q.val x,?_⟩
  · intro n e y
    obtain ⟨z,rfl⟩ := q.onto y
    obtain ⟨a,v⟩ := C.divisible T.divisible n e z
    exact ⟨_,(q.toArrow.pow a n).symm.trans (congrArg q.val v)⟩
  intro e
  obtain ⟨n,p,w⟩ := (q.kernel _).mp e
  apply p.ne'
  apply (u n).2 _ (N.lt_next n)
  change power (C.get x n.val) n = _
  rw [←C.repeat_at n.nat,w,C.one n.nat]

def span (K : Point G → Prop) (x : Point G) :=
  ∃ n : V.N, 0 < n ∧ K (power x n)

theorem span_group (a : Abelian G) (b : Cyclic.Group K') : Cyclic.Group (span K') := by
  refine ⟨?_,⟨1,zero_lt_one,by rw [Exponents.unit];exact b.one⟩,?_,?_⟩
  · intro _ _ _ u
    apply DP.exN
    exact (DP.ltN (DN.const _ _) (DN.read (DF.here _))).both
      (b.1 (internal_power u.up (DN.read (DF.here _))))
  · rintro x y ⟨n,e,u⟩ ⟨m,f,v⟩
    refine ⟨_,mul_pos e f,?_⟩
    rw [prod (a x y),Exponents.mul,mul_comm n m,Exponents.mul]
    exact b.times (b.pow u _) (b.pow v _)
  rintro x ⟨n,e,u⟩
  exact ⟨_,e,by rw [Exponents.inv];exact b.inv u⟩
end Rational
end Interval
end IU1636.Relative
