import Proper872

/-!
Changing the finite window before cancellation. All maps here are sets in
the original structure. The construction does not need finiteness of the
windows, and the extra coordinates are retained on both sides of the lift.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {K L B F P g : V}

include h in
theorem dyadic_restrict {x X Y Z : V} (s : M.Sub X Y) (fx : M.IsFun x Y Z) :
    ∃ t, M.IsFun t X Z ∧ M.Sub t x := by
  obtain ⟨t,ft,et⟩ := h.function X Z (fun i v => M.App x i v) (by zf_form) (by
    intro i hi
    obtain ⟨v,hv,xv,u⟩ := fx.2 _ (s _ hi)
    exact ⟨v,hv,xv,fun _ _ => u _⟩)
  refine ⟨t,ft,?_⟩
  intro d hd
  obtain ⟨i,v,_,_,rfl⟩ := ft.1 _ hd
  exact ((et i v).mp hd).2.2

include h in
theorem dyadic_patch {X Y T a b Z : V} (s : M.Sub X Y)
    (e : ∀ d, M.E d T ↔ M.E d Y ∧ ¬ M.E d X)
    (fa : M.IsFun a X Z) (fb : M.IsFun b T Z) :
    ∃ f, M.IsFun f Y Z ∧ M.Sub a f ∧ M.Sub b f := by
  let R := fun i v => M.App a i v ∨ M.App b i v
  have tot (i) (hi : M.E i Y) :
      ∃ v, M.E v Z ∧ R i v ∧ ∀ w, M.E w Z → R i w → w = v := by
    by_cases k : M.E i X
    · obtain ⟨v,hv,av,u⟩ := fa.2 _ k
      refine ⟨v,hv,.inl av,?_⟩
      rintro w _ (aw|bw)
      · exact u _ aw
      · exact (((e i).mp (h.app_mem fb bw).1).2 k).elim
    · obtain ⟨v,hv,bv,u⟩ := fb.2 _ ((e i).mpr ⟨hi,k⟩)
      refine ⟨v,hv,.inr bv,?_⟩
      rintro w _ (aw|bw)
      · exact (k (h.app_mem fa aw).1).elim
      · exact u _ bw
  obtain ⟨f,ff,ef⟩ := h.function Y Z R (by unfold R; zf_form) tot
  refine ⟨f,ff,?_,?_⟩
  · intro d hd
    obtain ⟨i,v,hi,hv,rfl⟩ := fa.1 _ hd
    exact (ef _ _).mpr ⟨s _ hi,hv,.inl hd⟩
  · intro d hd
    obtain ⟨i,v,hi,hv,rfl⟩ := fb.1 _ hd
    exact (ef _ _).mpr ⟨((e i).mp hi).1,hv,.inr hd⟩

include h in
private theorem dyadic_restrict_eq {X Y Z a b x : V}
    (fa : M.IsFun a X Z) (fb : M.IsFun b X Z) (fx : M.IsFun x Y Z)
    (ax : M.Sub a x) (bx : M.Sub b x) : a = b := by
  apply h.fun_ext fa fb
  intro i hi v av
  obtain ⟨w,_,bw,_⟩ := fb.2 _ hi
  obtain rfl := h.app_unique fx (show M.App x i v from ax _ av) (bx _ bw : M.App x i w)
  exact bw

include h in
private theorem dyadic_patch_eq {X Y T a b x y Z : V}
    (e : ∀ d, M.E d T ↔ M.E d Y ∧ ¬ M.E d X)
    (fa : M.IsFun a X Z) (fb : M.IsFun b T Z) (fx : M.IsFun x Y Z) (fy : M.IsFun y Y Z)
    (ax : M.Sub a x) (bx : M.Sub b x) (ay : M.Sub a y) (by' : M.Sub b y) : x = y := by
  apply h.fun_ext fx fy
  intro i hi v xv
  by_cases k : M.E i X
  · obtain ⟨w,_,aw,_⟩ := fa.2 _ k
    obtain rfl := h.app_unique fx xv (ax _ aw : M.App x i w)
    exact ay _ aw
  · obtain ⟨w,_,bw,_⟩ := fb.2 _ ((e i).mpr ⟨hi,k⟩)
    obtain rfl := h.app_unique fx xv (bx _ bw : M.App x i w)
    exact by' _ bw

set_option maxHeartbeats 1500000 in
/-- Extending each assignment in B into F suffices. The unused coordinates
are a common factor of the source and target of the resulting injection. -/
theorem dyadic_lift (s : M.Sub K L) (b : M.Sub B (h.space K M.two))
    (f : ∀ x y, M.E x B → M.IsFun y L M.two → M.Sub x y → M.E y F)
    (inj : M.Injects g (h.prod P F) (h.space L M.two)) :
    ∃ T u, M.Sub T L ∧ M.Injects u (h.prod (h.prod P B) (h.space T M.two))
      (h.prod (h.space K M.two) (h.space T M.two)) := by
  obtain ⟨T,e⟩ := h.sep L (fun d => ¬ M.E d K) (by zf_form)
  have st : M.Sub T L := fun _ hd => ((e _).mp hd).1
  let D := h.prod (h.prod P B) (h.space T M.two)
  let R := h.prod (h.space K M.two) (h.space T M.two)
  let A := fun i j => ∃ p a t x y c d,
    i = M.op (M.op p a) t ∧ j = M.op c d ∧ M.E x (h.space L M.two) ∧
    M.App g (M.op p x) y ∧ M.Sub a x ∧ M.Sub t x ∧ M.Sub c y ∧ M.Sub d y
  have dec : M.FO (fun z : V × V => A z.1 z.2) := by
    unfold A Sub
    zf_form
  have tot (i) (hi : M.E i D) :
      ∃ j, M.E j R ∧ A i j ∧ ∀ k, M.E k R → A i k → k = j := by
    obtain ⟨pa,t,hpa,ht,rfl⟩ := h.prod_iff.mp hi
    obtain ⟨p,a,hp,ha,rfl⟩ := h.prod_iff.mp hpa
    have fa := h.space_iff.mp (b _ ha)
    have ft := h.space_iff.mp ht
    obtain ⟨x,fx,ax,tx⟩ := h.dyadic_patch s e fa ft
    obtain ⟨y,hy,gy,_⟩ := inj.1.2 _ (h.op_mem.mpr ⟨hp,f _ _ ha fx ax⟩)
    have fy := h.space_iff.mp hy
    obtain ⟨c,fc,cy⟩ := h.dyadic_restrict s fy
    obtain ⟨d,fd,dy⟩ := h.dyadic_restrict st fy
    refine ⟨M.op c d,h.op_mem.mpr ⟨h.space_iff.mpr fc,h.space_iff.mpr fd⟩,
      ⟨p,a,t,x,y,c,d,rfl,rfl,h.space_iff.mpr fx,gy,ax,tx,cy,dy⟩,?_⟩
    rintro _ hk ⟨p',a',t',x',y',c',d',u,rfl,hx',gy',ax',tx',cy',dy'⟩
    obtain ⟨v,et⟩ := h.op_inj.mp u
    obtain ⟨ep,ea⟩ := h.op_inj.mp v
    subst p' a' t'
    have ex := h.dyadic_patch_eq e fa ft fx (h.space_iff.mp hx') ax tx ax' tx'
    subst x'
    have ey := h.app_unique inj.1 gy gy'
    subst y'
    obtain ⟨hc',hd'⟩ := h.op_mem.mp hk
    exact h.op_inj.mpr ⟨h.dyadic_restrict_eq (h.space_iff.mp hc') fc fy cy' cy,
      h.dyadic_restrict_eq (h.space_iff.mp hd') fd fy dy' dy⟩
  obtain ⟨u,fu,eu⟩ := h.function D R A dec tot
  refine ⟨T,u,st,fu,?_⟩
  intro i j k ik jk
  obtain ⟨hi,hk,p,a,t,x,y,c,d,rfl,rfl,hx,gy,ax,tx,cy,dy⟩ := (eu _ _).mp ik
  obtain ⟨hj,_,p',a',t',x',y',c',d',rfl,v,_,gy',ax',tx',cy',dy'⟩ := (eu _ _).mp jk
  obtain ⟨ec,ed⟩ := h.op_inj.mp v
  subst c' d'
  obtain ⟨hc,hd⟩ := h.op_mem.mp hk
  have ey := h.dyadic_patch_eq e (h.space_iff.mp hc) (h.space_iff.mp hd)
    (h.space_iff.mp (h.app_mem inj.1 gy).2) (h.space_iff.mp (h.app_mem inj.1 gy').2)
    cy dy cy' dy'
  subst y'
  obtain ⟨ep,ex⟩ := h.op_inj.mp (inj.2 _ _ _ gy gy')
  subst p' x'
  obtain ⟨hpa,ht⟩ := h.op_mem.mp hi
  obtain ⟨hpa',ht'⟩ := h.op_mem.mp hj
  have fa := h.space_iff.mp (b _ (h.op_mem.mp hpa).2)
  have fa' := h.space_iff.mp (b _ (h.op_mem.mp hpa').2)
  have fx := h.space_iff.mp hx
  exact h.op_inj.mpr ⟨h.op_inj.mpr ⟨rfl,h.dyadic_restrict_eq fa fa' fx ax ax'⟩,
    h.dyadic_restrict_eq (h.space_iff.mp ht) (h.space_iff.mp ht') fx tx tx'⟩

end IU872.ZF.Ops.Model
