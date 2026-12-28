import CyclicSaturation1636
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
namespace Cyclic
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}

theorem Plus.le (q : Group B') (k : Included K' B') (x : B' x') (y : Plus K' x' y') : B' y' := by
  obtain ⟨i,j,t⟩ := y
  have r := q.times (k _ t) (q.inv (q.difference x i j))
  rwa [mul_inv_cancel_right] at r

theorem plus_hull (g : Abelian G) (b : Definable K') (x : Point G) :
    Hull (Insert K' x) = Plus (Hull K') x := by
  funext y
  exact propext ⟨plus_le g (hull_group b) (fun _ u => seed u) _ _,
    fun v => v.le (hull_group (insertD b x)) (mono (fun _ e => Or.inl e)) (seed (.inr rfl))⟩

namespace Pivot
variable (piv : Pivot K' i' x' z' j')
include piv

theorem positive (g : Abelian G) (b : Group K') (u : K' (power y' i' * power x' k')) :
    Plus (Slice K' i') z' y' := by
  have s := saturated g b i'
  have w := s.times (s.inv (Saturate.pow b y' i')) (Saturate.seed u)
  rw [inv_mul_cancel_left] at w
  obtain ⟨m,e⟩ := piv.order.2 _ w
  have h := b.inv (piv.transfer g b m)
  rw [mul_inv_rev,inv_inv,g,←e] at h
  have t := b.times u h
  rw [←mul_assoc,mul_inv_cancel_right] at t
  refine ⟨m,0,?_⟩
  unfold Slice
  rw [delta,start,inv_one,mul_one,prod (g _ _)]
  exact t

theorem reduces (g : Abelian G) (b : Group K') (u : Plus K' x' (power y' i')) :
    Plus (Slice K' i') z' y' := by
  obtain ⟨i,j,r⟩ := u
  rcases le_total j i with l|l
  · obtain ⟨n,rfl⟩ := N.gap l
    rw [add_comm,delta_gap] at r
    exact piv.positive g b r
  obtain ⟨n,rfl⟩ := N.gap l
  have v := b.inv r
  rw [mul_inv_rev,g,←delta_swap,add_comm,delta_gap,←inv] at v
  have t := (plus_group g (slice_group g b i') z').inv (piv.positive g b v)
  rwa [inv_inv] at t

theorem equality (g : Abelian G) (b : Group K') :
    Slice (Plus K' x') i' = Plus (Slice K' i') z' := by
  funext y
  apply propext
  refine ⟨fun e => piv.reduces g b e,fun e => ?_⟩
  exact e.le (slice_group g (plus_group g b x') i')
    (fun _ u => ⟨0,0,by simpa [Slice,delta] using u⟩) (piv.belongs b)

end Pivot

theorem free_step (d : Definable K') (h : Independent K')
    (e : ∀ n, Hull K' (power x' n) → n=0) (g : Abelian G) : Independent (Insert K' x') := by
  intro y b n r
  by_cases m : y=x'
  · subst y
    have l := e n (mono (K':=Without (Insert K' x') x') (fun _ p => p.1.resolve_right p.2) _ r)
    rw [l,start]
  have k := b.resolve_right m
  have v : Hull (Insert (Without K' y) x') (power y n) := by
    refine mono (K':=Without (Insert K' x') y) ?_ _ r
    rintro z ⟨c,w⟩
    exact c.elim (fun u => .inl ⟨u,w⟩) Or.inr
  rw [plus_hull g (withoutD d y)] at v
  have j := hull_group d
  exact h _ k n (j.peel (mono (fun _ u => u.1)) (j.pow (seed k) n) v e)

end Cyclic
end Interval
end IU1636.Relative
