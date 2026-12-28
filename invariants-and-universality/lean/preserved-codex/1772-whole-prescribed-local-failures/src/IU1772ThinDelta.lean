import IU1772ThinReflect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


theorem delta (W : Space M) (W' : Space N) (sub : M ⊆ N) (sh : NoShort M N t)
    (H : Hyp M D L) (hn : Indexed M n) (reg : Regular M n) (dn : D ∈ n) (hi : i ∈ D)
    (ht : Indexed M t) (nt : Next M n t) (he : Indexed M e) (xm : X ∈ M)
    {a b f g : El t → ZFSet.{u}} (ax : ∀ j, a j ∈ X) (bx : ∀ j, b j ∈ X)
    (fm : ∀ j, f j ∈ M) (gm : ∀ j, g j ∈ M)
    (fb : Encoded N f) (bb : Encoded N b) (gb : Encoded N g)
    (top : ∀ j, Tier M e t t (a j) (f j)) (low : ∀ j, Tier M e t n (b j) (g j))
    (pad : ∀ j, b j ⊆ a j) (coh : ∀ j, g j ⊆ f j)
    (com : ∀ i j, CommonTop (a i) (f i) (a j) (f j)) :
    ∃ j d : El t, j.val ∈ d.val ∧
      Lock (b j ∪ b d) (g j ∪ g d) (b j) (g j) ∧
      Lock (b j ∪ b d) (g j ∪ g d) (b d) (g d) := by
  have rt := successor_regular W H hn reg dn hi ht nt
  have tr := same_regular W' sub sh ht.1 rt
  have rn := same_regular W' sub (fun _ h => sh _ (rt.1.1.1 _ nt.1 _ h)) hn.1 reg
  have it := high_index W' (sub ht.1) tr nt.1 dn
  have inc {a f k : ZFSet.{u}} (u : Tier M e t k a f) : f ⊆ prod e t := by
    intro p h
    obtain ⟨x,xm,y,ym,rfl⟩ := mem_prod.mp (u.2.1 h)
    exact pair_mem_prod.mpr ⟨u.1 xm,ym⟩
  have m := sub (W.prod he.1 ht.1)
  obtain ⟨A,am,r⟩ := Encoded.rows W' it.1 (sub he.1) bb (fun j => (low j).1)
  obtain ⟨F,lm,s⟩ := Encoded.rows W' it.1 m gb (fun j => inc (low j))
  obtain ⟨R,rm,u⟩ := Encoded.rows W' it.1 m fb (fun j => inc (top j))
  have l := patterns W W' sub sh H hn reg dn hi ht nt he xm it tr am lm bb bx gm low r s
  have ur := cap_bound W H ht rt (fun j => W.down xm (ax j)) fm top u
  obtain ⟨z,zt,hz,ne,cf,cl,cp⟩ := reflect_both W' it.1 tr nt.1 rn dn hi
    (pioneers_mem W' it.1 (sub he.1) am lm) l (cap_mem W' it.1 (sub he.1) rm) ur
  let d : El t := ⟨z,zt⟩
  have bm := W.down xm (bx d)
  obtain ⟨j,p,q⟩ := reflected_locks W' it rt.1.1 (sub hn.1) (sub he.1) am top low pad coh com
    r s u ur d hz ne cf cl cp (sub bm) (sub (gm d)) (transfer_small sub (low d).2.2.1)
    (transfer_small sub (lower_size W H hn reg he ht bm (gm d) (low d)))
  exact ⟨j,d,p,q⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
