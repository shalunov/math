import DyadicAE
import Statement872

/-!
Split a window into two disjoint pieces. The assembly graph works for
any set of values. Its inverse on binary assignments transports the
finite price test to pairs without altering the price word.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 1500000

include h in
theorem split_eq {K L W x y a b X : V} (diff : M.Diff W K L)
    (fx : M.IsFun x K X) (fy : M.IsFun y L X)
    (fa : M.IsFun a W X) (fb : M.IsFun b W X)
    (xa : M.Sub x a) (ya : M.Sub y a) (xb : M.Sub x b) (yb : M.Sub y b) : a = b := by
  apply h.fun_ext fa fb
  intro i hi v av
  by_cases ik : M.E i K
  · obtain ⟨w,_,xw,_⟩ := fx.2 _ ik
    obtain rfl := h.app_unique fa av (xa _ xw : M.App a i w)
    exact xb _ xw
  · obtain ⟨w,_,yw,_⟩ := fy.2 _ ((diff _).mpr ⟨hi,ik⟩)
    obtain rfl := h.app_unique fa av (ya _ yw : M.App a i w)
    exact yb _ yw

theorem split_graph {I J K X : V} (sub : M.Sub I J) (diff : M.Diff J I K) :
    ∃ g, M.IsFun g (h.prod (h.space I X) (h.space K X)) (h.space J X) ∧
      ∀ x y a, M.App g (M.op x y) a ↔ M.IsFun x I X ∧ M.IsFun y K X ∧
        M.IsFun a J X ∧ M.Sub x a ∧ M.Sub y a := by
  let P := fun i a => ∃ x y, i = M.op x y ∧ M.Sub x a ∧ M.Sub y a
  have tot (i) (hi : M.E i (h.prod (h.space I X) (h.space K X))) :
      ∃ a, M.E a (h.space J X) ∧ P i a ∧ ∀ b, M.E b (h.space J X) → P i b → b = a := by
    obtain ⟨x,y,hx,hy,rfl⟩ := h.prod_iff.mp hi
    have fx := h.space_iff.mp hx
    have fy := h.space_iff.mp hy
    obtain ⟨a,fa,xa,ya⟩ := h.dyadic_patch sub diff fx fy
    refine ⟨a,h.space_iff.mpr fa,⟨x,y,rfl,xa,ya⟩,?_⟩
    rintro b hb ⟨x',y',eq,xb,yb⟩
    obtain ⟨ex,ey⟩ := h.op_inj.mp eq
    subst x' y'
    exact h.split_eq diff fx fy (h.space_iff.mp hb) fa xb yb xa ya
  obtain ⟨g,fg,eg⟩ := h.function _ _ P (by unfold P Sub; zf_form) tot
  refine ⟨g,fg,?_⟩
  intro x y a
  rw [eg,h.op_mem,h.space_iff,h.space_iff,h.space_iff]
  constructor
  · rintro ⟨⟨fx,fy⟩,fa,u,v,e,ua,va⟩
    obtain ⟨eu,ev⟩ := h.op_inj.mp e
    subst u v
    exact ⟨fx,fy,fa,ua,va⟩
  · rintro ⟨fx,fy,fa,xa,ya⟩
    exact ⟨⟨fx,fy⟩,fa,x,y,rfl,xa,ya⟩

/-- Assemble each certified pair, apply the price injection, and then
restrict its output to each of the two pieces. -/
theorem split_price {K L W k B R : V} (sub : M.Sub K W) (diff : M.Diff W K L)
    (typed : M.Sub R (h.prod (h.space K M.two) (h.space L M.two)))
    (cert : ∀ x y a, M.App R x y → M.IsFun a W M.two →
      M.Sub x a → M.Sub y a → M.E a B)
    (price : M.DPrice k B (h.space W M.two)) :
    M.DPrice k R (h.prod (h.space K M.two) (h.space L M.two)) := by
  obtain ⟨g,fg,eg⟩ := h.split_graph (X := M.two) sub diff
  obtain ⟨f,inj⟩ := h.dprice_iff.mp price
  have one {i j a} (ia : M.App g i a) (ja : M.App g j a) : i = j := by
    obtain ⟨x,y,_,_,rfl⟩ := h.prod_iff.mp (h.app_mem fg ia).1
    obtain ⟨u,v,_,_,rfl⟩ := h.prod_iff.mp (h.app_mem fg ja).1
    obtain ⟨fx,fy,fa,xa,ya⟩ := (eg _ _ _).mp ia
    obtain ⟨fu,fv,_,ua,va⟩ := (eg _ _ _).mp ja
    exact h.op_inj.mpr ⟨h.dprice_sub_eq fx fu fa xa ua,h.dprice_sub_eq fy fv fa ya va⟩
  let D := h.prod (h.space k M.two) R
  let C := h.prod (h.space K M.two) (h.space L M.two)
  let P := fun i j => ∃ p u a b, i = M.op p u ∧ M.App g u a ∧
    M.App f (M.op p a) b ∧ M.App g j b
  have tot (i) (hi : M.E i D) :
      ∃ j, M.E j C ∧ P i j ∧ ∀ j', M.E j' C → P i j' → j' = j := by
    obtain ⟨p,u,hp,hu,rfl⟩ := h.prod_iff.mp hi
    obtain ⟨a,_,ua,_⟩ := fg.2 _ (typed _ hu)
    have ha : M.E a B := by
      obtain ⟨x,y,_,_,rfl⟩ := h.prod_iff.mp (typed _ hu)
      obtain ⟨_,_,fa,xa,ya⟩ := (eg _ _ _).mp ua
      exact cert x y a hu fa xa ya
    obtain ⟨b,hb,ab,_⟩ := inj.1.2 _ (h.op_mem.mpr ⟨hp,ha⟩)
    have fb := h.space_iff.mp hb
    have sl : M.Sub L W := fun _ e => ((diff _).mp e).1
    obtain ⟨x,fx,xb⟩ := h.dyadic_restrict sub fb
    obtain ⟨y,fy,yb⟩ := h.dyadic_restrict sl fb
    have jb := (eg _ _ _).mpr ⟨fx,fy,fb,xb,yb⟩
    refine ⟨_,(h.app_mem fg jb).1,⟨p,u,a,b,rfl,ua,ab,jb⟩,?_⟩
    rintro j' _ ⟨p',u',a',b',e,ua',ab',jb'⟩
    obtain ⟨ep,eu⟩ := h.op_inj.mp e
    subst p' u'
    have ea := h.app_unique fg ua ua'
    subst a'
    have eb := h.app_unique inj.1 ab ab'
    subst b'
    exact one jb' jb
  obtain ⟨t,ft,et⟩ := h.function D C P (by unfold P; zf_form) tot
  refine h.dprice_iff.mpr ⟨t,ft,?_⟩
  intro i j v iv jv
  obtain ⟨_,_,p,u,a,b,rfl,ua,ab,vb⟩ := (et _ _).mp iv
  obtain ⟨_,_,p',u',a',b',rfl,ua',ab',vb'⟩ := (et _ _).mp jv
  have eb := h.app_unique fg vb vb'
  subst b'
  obtain ⟨ep,ea⟩ := h.op_inj.mp (inj.2 _ _ _ ab ab')
  subst a'
  exact h.op_inj.mpr ⟨ep,one ua ua'⟩

end IU872.ZF.Ops.Model
