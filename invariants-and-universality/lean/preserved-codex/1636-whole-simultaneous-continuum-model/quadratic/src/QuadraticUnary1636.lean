import QuadraticSlots1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}

namespace Free
def entry (R' : Free P) (i z x : V.obj) (Q : Space s) := Q.scale (V.ev z (R'.D.idx.lin i)) x

theorem unary (u : Alphabet V.toSets s.base L) (d : TripleFree Q γ)
    (t : Models Q L E γ) (p : R'.Relator L E z) (a : V.mem x Q.X) (b : V.mem i V.omega) :
    Q.plus (R'.entry i z x Q) (R'.wt i i z (γ x x) Q) = Q.O := by
  have v := (d.right a).into a
  have k := R'.D.idx.first b
  have m (j) (_ : V.mem j V.omega) := pulse_mem a i j
  obtain ⟨r,c⟩ := R'.subst_exists d (pulseDF Q i x) m
  have w := eval_zero u d t p c (pulseDF Q i x) m
  refine Eq.trans ?_ w
  apply R'.D.ext ((scalar_linear R'.D.basis k a).sum (R'.wt_linear b b v)) c.lin _ _
    (relator_mem p)
  · intro j l
    rw [c.vars l,R'.wt_gen b b v l,Q.right (Q.smul (typed R'.D.basis k (R'.D.gen_mem l)) a)]
    refine (scalar_at R'.D.basis (R'.D.idx.first l) k a).trans ?_
    exact if_congr ⟨R'.D.idx.lin_inj b l,congrArg R'.D.idx.lin⟩ rfl rfl
  intro j l
  obtain ⟨j,q,g,h,rfl⟩ := (cross_spec _ _ _ _).mp l
  have y := scalar_at R'.D.basis (R'.D.idx.last l) k a
  rw [ite_eq_right (show R'.D.idx.lin i ≠ R'.D.idx.out (V.ordered j q) from R'.D.idx.diff b l)] at y
  rw [c.terms g h,mul_pulse d a a,R'.wt_out b b v g h]
  change Q.plus (Q.scale (V.ev (V.ev R'.D.f (R'.D.idx.out (V.ordered j q))) _) x) _ = _
  rw [y]
  split
  · exact Q.left v
  exact Q.left Q.zero

theorem terminal (d : TripleFree Q γ) (v : ∃ x, V.mem x Q.X ∧ x ≠ Q.O) :
    ∃ x, V.mem x Q.X ∧ x ≠ Q.O ∧ γ x x = Q.O := by
  obtain ⟨x,a,n⟩ := v
  by_cases h : γ x x = Q.O
  · exact ⟨x,a,n,h⟩
  exact ⟨_,(d.right a).into a,h,d.xyz a a ((d.right a).into a)⟩

theorem clear (u : Alphabet V.toSets s.base L) (d : TripleFree Q γ)
    (t : Models Q L E γ) (p : R'.Relator L E z) (b : V.mem i V.omega)
    (v : ∃ x, V.mem x Q.X ∧ x ≠ Q.O) :
    V.ev z (R'.D.idx.lin i) = s.z := by
  obtain ⟨x,a,n,h⟩ := terminal d v
  have w := unary u d t p a b
  have j := typed R'.D.basis (R'.D.idx.first b) (relator_mem p)
  have k := typed R'.D.basis (R'.slot_mem b b) (relator_mem p)
  rw [entry,wt,h,Q.sz k,Q.right (Q.smul j a)] at w
  by_contra q
  obtain ⟨l,e,r⟩ := s.inverse j q
  apply n
  rw [←Q.unit a,←r,Q.prod e j a,w,Q.sz e]

theorem diagonal (u : Alphabet V.toSets s.base L) (d : TripleFree Q γ)
    (t : Models Q L E γ) (p : R'.Relator L E z) (a : V.mem x Q.X) (b : V.mem i V.omega) :
    R'.wt i i z (γ x x) Q = Q.O := by
  by_cases h : x = Q.O
  · have k := typed R'.D.basis (R'.slot_mem b b) (relator_mem p)
    rw [wt,h,(d.right Q.zero).zero,Q.sz k]
  have w := unary u d t p a b
  rw [entry,clear u d t p b ⟨x,a,h⟩,Q.zs a,Q.left ((R'.wt_linear b b ((d.right a).into a)).into
    (relator_mem p))] at w
  exact w
end Free

end Quadratic
end Interval
end IU1636.Relative
