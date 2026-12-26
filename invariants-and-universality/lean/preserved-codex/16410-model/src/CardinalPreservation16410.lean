import GroundCover16410

/-! No ground cardinal collapses. Small finite ordinals and ω are
handled internally, independently of any well-foundedness assumption. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
open ZFCModel
universe u

theorem ZFCModel.small_index {M : ZFCModel.{u}} {b k : M.obj} (hk : M.Card k)
    (u : M.mem M.omega k) (hb : M.mem b k) :
    ∃ d, M.InfiniteCard d ∧ M.mem d k ∧ M.AtMost b d := by
  obtain ⟨d,c,e,l⟩ := initial (ord_mem hk.1 hb)
  have hd : M.mem d k := l.elim (fun t => t.symm ▸ hb) (fun t => hk.1.1 _ hb _ t)
  rcases hk.1.2.2 _ _ hd u with q|q|q
  · exact ⟨d,⟨c,.inl q⟩,hd,small_of_equinum e⟩
  · exact ⟨M.omega,⟨M.omega_card,.inl rfl⟩,u,
      ZFCModel.trans (small_of_equinum e) (sub_bound (M.omega_ord.1 _ q))⟩
  · exact ⟨d,⟨c,.inr q⟩,hd,small_of_equinum e⟩

theorem ZFCModel.finite_card (M : ZFCModel.{u}) {a : M.obj} (h : M.mem a M.omega) :
    M.Card a := by
  have pigeon : ∀ n, M.mem n M.omega → ¬M.AtMost (M.succ n) n := by
    have t : ∀ n, M.mem n M.omega → ∀ b, b = M.succ n → ¬M.AtMost b n := by
      refine M.induct (M.env M.omega) (fun s => ∀ b, b = M.succ (s 0) → ¬M.AtMost b (s 0))
        (by sets16410) ?_ ?_
      · change ∀ b, b = M.succ M.empty → ¬ M.AtMost b M.empty
        rintro _ rfl ⟨_,hf,_⟩
        exact M.laws.empty_spec _ (hf.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1
      · intro n _ ih
        change ∀ b, b = M.succ (M.succ n) → ¬ M.AtMost b (M.succ n)
        rintro _ rfl p
        exact ih _ rfl (delete_bound p ((M.mem_succ _ _).mpr (.inr rfl))
          (fun _ e => (M.mem_succ _ _).mpr (.inl e)) (not_self _ _))
    exact fun n hn => t _ hn _ rfl
  have o := ord_mem M.omega_ord h
  refine ⟨o,?_⟩
  intro b hb e
  apply pigeon _ (M.omega_ord.1 _ h _ hb)
  refine ZFCModel.trans (sub_bound (b := a) ?_) (sym_bound e)
  intro x hx
  exact ((M.mem_succ _ _).mp hx).elim (o.1 _ hb x) (fun t => t.symm ▸ hb)

namespace GenericPair
variable (E : GenericPair.{u})

theorem ord_iff (a) : E.ground.Ordinal a ↔ E.extension.Ordinal (E.includeGround a) := by
  have tr (b) : E.ground.isTrans b ↔ E.extension.isTrans (E.includeGround b) := by
    constructor
    · intro t x hx y hy
      obtain ⟨u,hu,rfl⟩ := (E.membership _ _).mp hx
      obtain ⟨v,hv,rfl⟩ := (E.membership _ _).mp hy
      exact (E.lift_mem _ _).mpr (t _ hu _ hv)
    · intro t x hx y hy
      exact (E.lift_mem _ _).mp (t _ ((E.lift_mem _ _).mpr hx) _ ((E.lift_mem _ _).mpr hy))
  constructor
  · intro h
    refine ⟨(tr _).mp h.1,?_,?_⟩
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := (E.membership _ _).mp hx
      exact (tr _).mp (h.2.1 _ hu)
    · intro x y hx hy
      obtain ⟨u,hu,rfl⟩ := (E.membership _ _).mp hx
      obtain ⟨v,hv,rfl⟩ := (E.membership _ _).mp hy
      rw [E.lift_mem,E.lift_mem]
      exact (h.2.2 _ _ hu hv).imp_left (congrArg E.includeGround)
  · intro h
    refine ⟨(tr _).mpr h.1,fun _ t => (tr _).mpr (h.2.1 _ ((E.lift_mem _ _).mpr t)),?_⟩
    intro x y hx hy
    have t := h.2.2 _ _ ((E.lift_mem _ _).mpr hx) ((E.lift_mem _ _).mpr hy)
    rw [E.lift_mem,E.lift_mem] at t
    exact t.imp_left (E.injective _ _)

theorem lift_bound {A B} (h : E.ground.AtMost A B) :
    E.extension.AtMost (E.includeGround A) (E.includeGround B) := by
  obtain ⟨f,hf,j⟩ := h
  obtain ⟨q,t⟩ := E.lift_map hf
  refine ⟨_,q,?_⟩
  intro x y hx hy e
  obtain ⟨u,hu,rfl⟩ := (E.membership _ _).mp hx
  obtain ⟨v,hv,rfl⟩ := (E.membership _ _).mp hy
  rw [t _ hu,t _ hv] at e
  exact congrArg _ (j _ _ hu hv (E.injective _ _ e))

theorem preserves_cards (raw : E.relationNames) : E.cards := by
  intro a
  constructor
  · intro h
    rcases compare_ord h.1 E.ground.omega_ord with t|t|t
    · rw [t,E.lift_omega]
      exact E.extension.omega_card
    · have p := (E.lift_mem _ _).mpr t
      rw [E.lift_omega] at p
      exact E.extension.finite_card p
    refine ⟨(E.ord_iff _).mp h.1,?_⟩
    intro z hz e
    obtain ⟨b,hb,rfl⟩ := (E.membership _ _).mp hz
    obtain ⟨d,c,hd,u⟩ := small_index h t hb
    obtain ⟨f,hf,_,o⟩ := e
    obtain ⟨C,_,l,hit⟩ := E.ground_cover raw c u hf
    apply smaller h hd
    refine ZFCModel.trans (sub_bound ?_) l
    intro y hy
    obtain ⟨x,hx,p⟩ := o _ ((E.lift_mem _ _).mpr hy)
    obtain ⟨i,hi,rfl⟩ := (E.membership _ _).mp hx
    exact hit _ _ hi hy (p ▸ (hf.2 _ hx).2)
  · intro h
    refine ⟨(E.ord_iff _).mpr h.1,?_⟩
    intro b hb e
    exact h.2 _ ((E.lift_mem _ _).mpr hb)
      (antisymm (E.lift_bound (small_of_equinum e)) (E.lift_bound (sym_bound e)))

end GenericPair
end IU16410
