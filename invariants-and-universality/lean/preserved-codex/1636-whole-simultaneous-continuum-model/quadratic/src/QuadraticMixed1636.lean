import QuadraticUnary1636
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
theorem mixed (u : Alphabet V.toSets s.base L) (d : TripleFree Q γ)
    (t : Models Q L E γ) (p : R'.Relator L E z)
    (a : V.mem x Q.X) (b : V.mem y Q.X) (k : V.mem i V.omega) (l : V.mem j V.omega) :
    Q.plus (R'.wt i j z (γ x y) Q) (R'.wt j i z (γ y x) Q) = Q.O := by
  let v := pulse Q i x
  let w := pulse Q j y
  let S := fun m => Q.plus (v m) (w m)
  have r (m) (_ : V.mem m V.omega) := pulse_mem a i m
  have s' (m) (_ : V.mem m V.omega) := pulse_mem b j m
  have m (t) (h : V.mem t V.omega) := Q.add (r t h) (s' t h)
  have g : InternalFn V S := fun h => Q.dp (pulseDF Q i x h) (pulseDF Q j y h)
  obtain ⟨A,h⟩ := R'.subst_exists d (pulseDF Q i x) r
  obtain ⟨B,q⟩ := R'.subst_exists d (pulseDF Q j y) s'
  obtain ⟨C,c⟩ := R'.subst_exists d g m
  have e := eval_zero u d t p h (pulseDF Q i x) r
  have f := eval_zero u d t p q (pulseDF Q j y) s'
  have n := eval_zero u d t p c g m
  have vx := (d.right a).into b
  have vy := (d.right b).into a
  have T := (R'.wt_linear k l vx).sum (R'.wt_linear l k vy)
  have D (j') (t : V.mem j' V.omega) :
      Q.plus (Q.plus (V.ev A (R'.D.gen j')) (V.ev B (R'.D.gen j')))
        (Q.plus (R'.wt i j (R'.D.gen j') (γ x y) Q) (R'.wt j i (R'.D.gen j') (γ y x) Q)) =
      V.ev C (R'.D.gen j') := by
    rw [h.vars t,q.vars t,c.vars t,R'.wt_gen k l vx t,R'.wt_gen l k vy t,
      Q.right Q.zero,Q.right (m _ t)]
  have Z : ∀ t, V.mem t P.X → Q.plus (Q.plus (V.ev A t) (V.ev B t))
      (Q.plus (R'.wt i j t (γ x y) Q) (R'.wt j i t (γ y x) Q)) = V.ev C t := by
    intro t ht
    refine R'.D.ext ((h.lin.sum q.lin).sum T) c.lin D ?_ ht
    intro t ht
    obtain ⟨r',w',p',q',rfl⟩ := (cross_spec _ _ _ _).mp ht
    rw [h.terms p' q',q.terms p' q',c.terms p' q',R'.wt_out k l vx p' q',R'.wt_out l k vy p' q',
      ←mul_pulse d a b i j r' w',←mul_pulse d b a j i r' w']
    unfold S v w
    have u := r _ p'
    have v := s' _ p'
    have a' := r _ q'
    have b' := s' _ q'
    rw [(d.left (Q.add a' b')).add u v,(d.right u).add a' b',(d.right v).add a' b']
    have i := (d.right u).into a'
    have j := (d.right u).into b'
    have k := (d.right v).into a'
    have l := (d.right v).into b'
    rw [Q.comm k l, Q.mix i l j k]
  have Z' := Z _ (relator_mem p)
  rw [e,f,n,Q.right Q.zero,Q.left (T.into (relator_mem p))] at Z'
  exact Z'
end Free

end Quadratic
end Interval
end IU1636.Relative
