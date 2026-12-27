import MatchMarkov

/-!
Two finite price comparisons. The majority estimate tags the two pieces
of a partition with different bits. Weakening the exponent extends a
shorter word by a fixed zero word on the difference.
-/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {X A H g I R k l O : V}

private theorem majority_tag (diff : M.Diff X H A) (inj : M.Injects g A H) :
    ∃ e, M.Injects e X (h.prod M.two H) := by
  let P := fun x y => (M.E x H ∧ y = M.op M.zero x) ∨
    ∃ v, M.App g x v ∧ y = M.op (M.succ M.zero) v
  have tot (x) (hx : M.E x X) :
      ∃ y, M.E y (h.prod M.two H) ∧ P x y ∧ ∀ t, M.E t (h.prod M.two H) → P x t → t = y := by
    by_cases e : M.E x H
    · refine ⟨_,h.op_mem.mpr ⟨h.zero_bit,e⟩,.inl ⟨e,rfl⟩,?_⟩
      rintro t _ (⟨_,eq⟩|⟨v,gv,_⟩)
      · exact eq
      · exact (((diff _).mp (h.app_mem inj.1 gv).1).2 e).elim
    · obtain ⟨v,hv,gv,u⟩ := inj.1.2 _ ((diff x).mpr ⟨hx,e⟩)
      refine ⟨_,h.op_mem.mpr ⟨h.one_bit,hv⟩,.inr ⟨v,gv,rfl⟩,?_⟩
      rintro t _ (⟨bad,_⟩|⟨w,gw,rfl⟩)
      · exact (e bad).elim
      · exact h.op_inj.mpr ⟨rfl,u _ gw⟩
  obtain ⟨e,fe,ee⟩ := h.function _ _ P (by unfold P; zf_form) tot
  refine ⟨e,fe,?_⟩
  intro x y t xt yt
  rcases ((ee _ _).mp xt).2.2 with ⟨_,rfl⟩|⟨v,xv,rfl⟩ <;>
    rcases ((ee _ _).mp yt).2.2 with ⟨_,eq⟩|⟨w,yw,eq⟩
  · exact (h.op_inj.mp eq).2
  · exact (h.succ_ne_zero (h.op_inj.mp eq).1.symm).elim
  · exact (h.succ_ne_zero (h.op_inj.mp eq).1).elim
  · exact inj.2 _ _ _ xv ((h.op_inj.mp eq).2.symm ▸ yw)

theorem match_majority (dx : h.DFin X) (sub : M.Sub A X) :
    ∃ H g, M.Sub H X ∧ M.Injects g X (h.prod M.two H) ∧ (H = A ∨ M.Diff X A H) := by
  obtain ⟨B,diff⟩ := h.sep X (fun x => ¬ M.E x A) (by zf_form)
  by_cases small : ∃ g, M.Injects g B A
  · obtain ⟨g,ig⟩ := small
    obtain ⟨e,ie⟩ := h.majority_tag diff ig
    exact ⟨A,e,sub,ie,.inl rfl⟩
  · obtain ⟨g,ig⟩ := h.markov_reverse (h.df_sub dx sub) small
    have rev : M.Diff X B A := by
      intro x
      exact ⟨fun ax => ⟨sub _ ax,fun bx => ((diff _).mp bx).2 ax⟩,
        fun k => Classical.byContradiction (fun nx => k.2 ((diff _).mpr ⟨k.1,nx⟩))⟩
    obtain ⟨e,ie⟩ := h.majority_tag rev ig
    exact ⟨B,e,fun _ b => ((diff _).mp b).1,ie,.inr diff⟩

include h in
theorem cap_weaken (_hk : M.E k M.N) (_hl : M.E l M.N) (kl : M.Sub k l)
    (co : M.CostCover I R l O) : M.CostCover I R k O := by
  obtain ⟨T,diff⟩ := h.sep l (fun i => ¬ M.E i k) (by zf_form)
  obtain ⟨z,fz,_⟩ := h.const_fun T h.zero_bit
  refine ⟨co.1,h.cheap_iff.mpr ?_⟩
  intro n hn K ck B inside
  obtain ⟨g,inj⟩ := h.cheap_iff.mp co.2 n hn K ck B inside
  let P := fun i j => ∃ u b v, i = M.op u b ∧ M.IsFun v l M.two ∧ M.Sub u v ∧
    M.Sub z v ∧ M.App g (M.op v b) j
  have tot (i) (hi : M.E i (h.prod (h.space k M.two) B)) :
      ∃ j, M.E j (h.space K M.two) ∧ P i j ∧ ∀ t, M.E t (h.space K M.two) → P i t → t = j := by
    obtain ⟨u,b,hu,hb,rfl⟩ := h.prod_iff.mp hi
    have fu := h.space_iff.mp hu
    obtain ⟨v,fv,uv,zv⟩ := h.dyadic_patch kl diff fu fz
    obtain ⟨j,hj,gj,uj⟩ := inj.1.2 _ (h.op_mem.mpr ⟨h.space_iff.mpr fv,hb⟩)
    refine ⟨j,hj,⟨u,b,v,rfl,fv,uv,zv,gj⟩,?_⟩
    rintro t _ ⟨u',b',w,e,fw,uw,zw,gt⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    have eq : w = v := by
      apply h.fun_ext fw fv
      intro a ha x wx
      by_cases ak : M.E a k
      · obtain ⟨y,_,uy,_⟩ := fu.2 _ ak
        obtain rfl := h.app_unique fw wx (uw _ uy : M.App w a y)
        exact uv _ uy
      · obtain ⟨y,_,zy,_⟩ := fz.2 _ ((diff _).mpr ⟨ha,ak⟩)
        obtain rfl := h.app_unique fw wx (zw _ zy : M.App w a y)
        exact zv _ zy
    exact uj _ (eq ▸ gt)
  obtain ⟨e,fe,ee⟩ := h.function _ _ P (by unfold P Sub IsFun; zf_form) tot
  refine ⟨e,fe,?_⟩
  intro i j t a b
  obtain ⟨hi,_,u,x,v,rfl,fv,uv,_,vt⟩ := (ee _ _).mp a
  obtain ⟨hj,_,w,y,s,rfl,_,ws,_,st⟩ := (ee _ _).mp b
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp (inj.2 _ _ _ vt st)
  have fu := h.space_iff.mp (h.op_mem.mp hi).1
  have fw := h.space_iff.mp (h.op_mem.mp hj).1
  exact h.op_inj.mpr ⟨h.dprice_sub_eq fu fw fv uv ws,rfl⟩

end IU872.ZF.Ops.Model
