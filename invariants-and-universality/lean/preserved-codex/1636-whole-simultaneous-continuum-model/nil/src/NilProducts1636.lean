import NilRestrictions1636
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
namespace Nil
open Multiplication Language
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

variable {hi : V.mem i V.omega} {hj : V.mem j V.omega}
  {hk : V.mem k V.omega} {hl : V.mem l V.omega}

theorem product_zero (r : Respects V E X o M)
    (h : Identity V E (.prod i j hi hj) .zero) (v' : V.Map v V.omega X) :
    op V M (V.ev v i) (V.ev v j) = o := by
  by_cases e : i = j
  · subst j
    refine r.squares ?_ _ (ev_mem v' hi)
    intro Y d W m x hx
    obtain ⟨f,g,t⟩ := V.func V.omega Y (fun _ => x) (DF.const _ _) (fun _ _ => hx)
    have p := h _ _ _ m f g
    simpa only [Short.eval,t _ hi] using p
  refine r.flat ?_ _ _ (ev_mem v' hi) (ev_mem v' hj)
  intro Y d W m x y hx hy
  obtain ⟨f,g,p,q⟩ := assigning hx hy hi hj e
  simpa only [Short.eval,p,q] using h _ _ _ m f g

theorem flip (h : Identity V E (.prod i j hi hj) (.prod j i hj hi)) (e : i ≠ j) :
    Comm V E := by
  intro Y d W m x y hx hy
  obtain ⟨f,g,p,q⟩ := assigning hx hy hi hj e
  simpa only [Short.eval,p,q] using h _ _ _ m f g

def Subpair (i j k l : V.obj) := (k = i ∨ k = j) ∧ (l = i ∨ l = j)

theorem remove (h : Identity V E (.prod i j hi hj) (.prod k l hk hl))
    (e : ¬Subpair (V:=V) i j k l) : Identity V E (.prod i j hi hj) .zero := by
  intro X o M m v g
  obtain ⟨f,r,t⟩ := V.func V.omega X (fun a => if a = i ∨ a = j then V.ev v a else o)
    (branch (by cells1634) (by cells1634) (DF.const _ _))
    (by intro _ z;split;exact ev_mem g z;exact m.zero.1)
  have q := h _ _ _ m f r
  simp only [Short.eval,t i hi,t j hj,or_true,true_or,ite_true] at q
  change op V M (V.ev v i) (V.ev v j) = o
  rw [q]
  by_cases w : k = i ∨ k = j
  · rw [t _ hl,ite_eq_right (fun u => e ⟨w,u⟩)]
    exact (m.zero.2 _ (ev_mem r hk)).2
  rw [t _ hk,ite_eq_right w]
  exact (m.zero.2 _ (ev_mem r hl)).1

theorem products (r : Respects V E X o M) (v' : V.Map v V.omega X)
    (h : Identity V E (.prod i j hi hj) (.prod k l hk hl)) :
    op V M (V.ev v i) (V.ev v j) = op V M (V.ev v k) (V.ev v l) := by
  by_cases d : Subpair (V:=V) i j k l
  · by_cases b : Subpair (V:=V) k l i j
    · rcases d with ⟨p|p,q|q⟩ <;> subst k <;> subst l
      · obtain rfl := b.2.elim id id
        rfl
      · rfl
      · by_cases e : i = j
        · rw [e]
        exact r.comm (flip h e) _ _ (ev_mem v' hi) (ev_mem v' hj)
      · obtain rfl := b.1.elim id id
        rfl
    have y := remove h.symm b
    exact (product_zero r (h.trans y) v').trans (product_zero r y v').symm
  have x := remove h d
  exact (product_zero r x v').trans (product_zero r (h.symm.trans x) v').symm

end Nil
end Interval
end IU1636.Relative
