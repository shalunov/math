import CoinBudget

/-! An inside bank at precision one leaves at least half of the
assignments available. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 3000000

variable {A B H g : V}
include h

private theorem coin_unite (d : M.Diff H A B) (u : M.Injects g B A) :
    ∃ f, M.Injects f H (h.prod M.two A) ∧
      ∀ x y, M.App f x (M.op (M.succ M.zero) y) → M.App g x y := by
  let p := fun x t => (M.E x A ∧ t = M.op M.zero x) ∨
    ∃ y, M.App g x y ∧ t = M.op (M.succ M.zero) y
  have t (x) (hx : M.E x H) :
      ∃ y, M.E y (h.prod M.two A) ∧ p x y ∧ ∀ z, M.E z (h.prod M.two A) → p x z → z = y := by
    by_cases ha : M.E x A
    · refine ⟨_,h.op_mem.mpr ⟨h.zero_bit,ha⟩,.inl ⟨ha,rfl⟩,?_⟩
      rintro z _ (⟨_,e⟩|⟨_,e,_⟩)
      · exact e
      · exact (((d _).mp (h.app_mem u.1 e).1).2 ha).elim
    · obtain ⟨y,hy,gy,uy⟩ := u.1.2 _ ((d _).mpr ⟨hx,ha⟩)
      refine ⟨_,h.op_mem.mpr ⟨h.one_bit,hy⟩,.inr ⟨y,gy,rfl⟩,?_⟩
      rintro z _ (⟨e,_⟩|⟨w,gw,rfl⟩)
      · exact (ha e).elim
      · exact h.op_inj.mpr ⟨rfl,uy _ gw⟩
  obtain ⟨f,ff,ef⟩ := h.function _ _ p (by unfold p; zf_form) t
  refine ⟨f,⟨ff,?_⟩,?_⟩
  · intro i j k a b
    rcases ((ef _ _).mp a).2.2 with ⟨_,rfl⟩|⟨y,gy,rfl⟩ <;>
      rcases ((ef _ _).mp b).2.2 with ⟨_,e⟩|⟨z,gz,e⟩
    · exact (h.op_inj.mp e).2
    · exact (h.succ_ne_zero (h.op_inj.mp e).1.symm).elim
    · exact (h.succ_ne_zero (h.op_inj.mp e).1).elim
    · exact u.2 _ _ _ gy ((h.op_inj.mp e).2.symm ▸ gz)
  · intro x y xy
    rcases ((ef _ _).mp xy).2.2 with ⟨_,e⟩|⟨w,gw,e⟩
    · exact (h.succ_ne_zero (h.op_inj.mp e).1).elim
    · exact (h.op_inj.mp e).2.symm ▸ gw

theorem coin_bit_price (cap : M.DPrice (M.succ M.zero) A H) :
    ∃ r, M.Injects r (h.prod M.two A) H := by
  obtain ⟨g,u⟩ := h.dprice_iff.mp cap
  let p := fun x y => ∃ i a v, x = M.op i a ∧ M.App v M.zero i ∧ M.App g (M.op v a) y
  have t (x) (hx : M.E x (h.prod M.two A)) :
      ∃ y, M.E y H ∧ p x y ∧ ∀ z, M.E z H → p x z → z = y := by
    obtain ⟨i,a,hi,ha,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨v,fv,ev⟩ := h.const_fun (M.succ M.zero) hi
    obtain ⟨y,hy,gy,uy⟩ := u.1.2 _ (h.op_mem.mpr ⟨h.space_iff.mpr fv,ha⟩)
    refine ⟨y,hy,⟨i,a,v,rfl,ev _ h.ord_next,gy⟩,?_⟩
    rintro z _ ⟨j,b,w,e,wj,gz⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    have fw := h.space_iff.mp (h.op_mem.mp (h.app_mem u.1 gz).1).1
    have eq : v = w := by
      apply h.fun_ext fv fw
      intro l hl k vk
      obtain rfl := (h.succ.mp hl).resolve_left h.empty
      exact h.app_unique fv (ev _ h.ord_next) vk ▸ wj
    exact uy _ (eq.symm ▸ gz)
  obtain ⟨r,fr,er⟩ := h.function _ _ p (by unfold p; zf_form) t
  refine ⟨r,fr,?_⟩
  intro x y z xz yz
  obtain ⟨i,a,v,rfl,vi,gz⟩ := ((er _ _).mp xz).2.2
  obtain ⟨j,b,w,rfl,wj,gz'⟩ := ((er _ _).mp yz).2.2
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp (u.2 _ _ _ gz gz')
  have fv := h.space_iff.mp (h.op_mem.mp (h.app_mem u.1 gz).1).1
  exact h.op_inj.mpr ⟨h.app_unique fv vi wj,rfl⟩

theorem coin_remaining (dh : h.DFin H) (sa : M.Sub A H) (d : M.Diff H A B)
    (cap : M.DPrice (M.succ M.zero) A H) :
    ∃ f, M.Injects f H (h.prod M.two B) := by
  have db := h.df_sub dh (show M.Sub B H from fun _ e => ((d _).mp e).1)
  have more : ∃ g, M.Injects g A B := by
    apply Classical.byContradiction
    intro no
    obtain ⟨r,ir⟩ := h.markov_reverse db no
    obtain ⟨f,uf,ef⟩ := h.coin_unite d ir
    obtain ⟨_,i⟩ := h.coin_bit_price cap
    apply no
    apply h.coin_inverse ir
    intro y hy
    obtain ⟨x,fx⟩ := h.coin_onto dh uf i _ (h.op_mem.mpr ⟨h.one_bit,hy⟩)
    exact ⟨x,ef _ _ fx⟩
  obtain ⟨g,ig⟩ := more
  have d' : M.Diff H B A := fun x => ⟨fun e => ⟨sa _ e,fun a => ((d _).mp a).2 e⟩,
    fun e => Classical.byContradiction fun no => e.2 ((d _).mpr ⟨e.1,no⟩)⟩
  obtain ⟨f,ff,_⟩ := h.coin_unite d' ig
  exact ⟨f,ff⟩

end IU872.ZF.Ops.Model

