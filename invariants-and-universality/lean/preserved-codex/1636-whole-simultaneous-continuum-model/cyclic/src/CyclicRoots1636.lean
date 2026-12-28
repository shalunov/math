import CyclicCharacters1636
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

theorem mod_zero (h : Modulo i' j' 0) : ∃ a : V.N, j' = a*i' := by
  obtain ⟨u,v,e⟩ := h
  rw [zero_add] at e
  rcases le_total u v with l|l
  · obtain ⟨k,rfl⟩ := N.gap l
    exact ⟨k,add_right_cancel (by rw [e,add_mul,add_comm])⟩
  have d := mul_le_mul_of_nonneg_right l i'.nonneg
  refine ⟨0,?_⟩
  rw [zero_mul]
  apply le_antisymm _ j'.nonneg
  exact (N.plus j' 0 (u*i')).mp (by rw [zero_add,e];exact d)

abbrev root (D : Circle V) (d : V.N) (h : 0 < d) := D.mark 1 d h

theorem all_roots (D : Circle V) {x : Point D.G} (u : 0 < i') (e : power x i' = 1) :
    ∃ k : V.N, x = power (root D i' u) k := by
  obtain ⟨a,p,h,v⟩ := D.repr x
  have t : x = D.mark a p h := Point.ext v
  rw [t,D.repeat_mark] at e
  have r := (same h zero_lt_one).mp ((congrArg Point.v e).trans D.unit)
  unfold Exponents.Cross at r
  rw [mul_one,mul_one,zero_mul] at r
  obtain ⟨k,j⟩ := mod_zero r
  refine ⟨k,?_⟩
  rw [root,t,D.repeat_mark,one_mul]
  exact Point.ext ((same h u).mpr (Cross.exact_value j))

theorem root_division (D : Circle V) (u : 0 < i') (v : 0 < j')
    (e : i' = k'*j') : power (root D i' u) k' = root D j' v := by
  rw [root,D.repeat_mark,one_mul]
  exact Point.ext ((same u v).mpr (Cross.exact_value (by rw [one_mul,e])))

theorem cyclic_image (D : Circle V) {B : Point D.G → Prop} (g : Group B)
    (u : 0 < i') (a : ∀ x, B x → power x i' = 1) :
    ∃ d : V.N, ∃ h : 0 < d, B (root D d h) ∧
      ∀ x, B x → ∃ k : V.N, x = power (root D d h) k := by
  let y := root D i' u
  obtain ⟨p,m⟩ := g.period y
  have t : B (power y i') := by
    rw [show power y i' = 1 from (D.exact_order _ u).1]
    exact g.one
  obtain ⟨d,f⟩ := m.2 i' t
  have h := (factor_nonzero u f).2
  have e : power y p = root D d h := root_division D u h f
  refine ⟨d,h,e ▸ m.1,fun x b => ?_⟩
  obtain ⟨k,r⟩ := all_roots D u (a _ b)
  change x = power y k at r
  obtain ⟨j,l⟩ := m.2 _ (r ▸ b : B (power y k))
  exact ⟨j,by rw [r,l,mul,e]⟩

theorem root_bound (D : Circle V) (u : 0 < i') (v : 0 < j') (e : power (root D i' u) j' = 1) :
    i' ≤ j' := by
  obtain ⟨k,t⟩ := (D.exact_order _ u).mult u e
  exact (factor_le (factor_nonzero v t).2).trans_eq t.symm

theorem character_image (D : Circle V) (q : Arrow G D.G)
    (b : Group B') (s : Group K') (a : 0 < i') (u : ∀ x, B' x → K' (power x i'))
    (c : B' x') (v : 0 < j') (w : ∀ y n, B' y → Periodic K' y n → n ≤ j')
    (f : ∀ z, K' z → q.val z = 1) (e : q.val x' = root D j' v) :
    ∀ y, B' y → ∃ k : V.N, q.val y = power (q.val x') k := by
  obtain ⟨d,h,⟨y,l,r⟩,m⟩ := cyclic_image D (q.subgroup b) a (by
    rintro _ ⟨x,g,rfl⟩
    rw [←q.pow]
    exact f _ (u x g))
  obtain ⟨n,t⟩ := s.period y
  have low := root_bound D h (t.bound a (u y l)).1 (by rw [←r,←q.pow];exact f _ t.1)
  have high : j' ≤ d := by
    obtain ⟨k,j⟩ := m _ ⟨x',c,rfl⟩
    apply root_bound D v h
    rw [←e,j,←mul,mul_comm,mul]
    exact (congrArg (fun z => power z k) (D.exact_order d h).1).trans (unit k)
  obtain rfl := le_antisymm (low.trans (w _ _ l t)) high
  intro z g
  rw [e]
  exact m _ ⟨z,g,rfl⟩

end Cyclic
end Interval
end IU1636.Relative
