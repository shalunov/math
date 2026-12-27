import IU13B1Statement

/-! The continuum collapse and presentations with small coordinate
alphabets have small carriers below the inaccessible. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {k U d A B I R : M.obj}

theorem Small.mono (v : Small M k B) (h : M.AtMost A B) : Small M k A := by
  obtain ⟨d,t,r⟩ := v
  exact ⟨d,t,trans h r⟩

theorem Inaccessible.powers (h : Inaccessible M k) (v : Small M k I) :
    Small M k (M.power I) := by
  obtain ⟨a,ha,q⟩ := v
  exact (h.2.2.2 a ha).mono (power_mono q)

theorem Inaccessible.strict_next (h : Inaccessible M k) {x y : M.obj}
    (ix : M.InfiniteCard x) (n : M.Next x y) (hx : M.mem x k) :
    M.mem y k := by
  obtain ⟨a,ha,q⟩ := h.2.2.2 _ hx
  obtain ⟨d,c,t,r⟩ := initial (ord_mem h.1.1 ha)
  have dk := r.elim (fun e => show M.mem d k from e ▸ ha) fun e => h.1.1.1 _ ha _ e
  have contradiction (b : M.AtMost d x) : False := by
    obtain ⟨f,m,i⟩ := trans q (trans (small_of_equinum t) b)
    obtain ⟨D,u⟩ := M.cut x (M.env f)
      (fun s => ∃ z, M.atPair (s 1) z (s 0) ∧ ¬ M.mem (s 0) z) (by int16410)
    change ∀ v, M.mem v D ↔ M.mem v x ∧ ∃ z, M.atPair f z v ∧ ¬M.mem v z at u
    have z := (M.laws.power_spec x D).mpr (fun _ e => ((u _).mp e).1)
    have p := m.2 _ z
    have out : ¬M.mem (M.app f D) D := by
      intro s
      obtain ⟨_,Y,w,l⟩ := (u _).mp s
      have j : Y = D := i _ _ (pair_domain m w).1 z (map_at m w)
      rw [j] at l
      exact l s
    exact out ((u _).mpr ⟨p.1,D,p.2,out⟩)
  rcases h.1.1.2.2 _ _ dk hx with e|e|e
  · subst d
    exact (contradiction (M.refl_bound _)).elim
  · exact (contradiction (sub_bound (ix.1.1.1 _ e))).elim
  · rcases n.2.2 _ c e with v|v
    · exact v.symm ▸ dk
    · exact h.1.1.1 _ dk _ v

theorem Inaccessible.one (h : Inaccessible M k) : M.mem M.omegaOne k :=
  h.strict_next ⟨M.omega_card,.inl rfl⟩ M.laws.omegaOne_spec h.2.1

theorem Inaccessible.two (h : Inaccessible M k) : M.mem M.omegaTwo k :=
  h.strict_next (one_inf M) M.laws.omegaTwo_spec h.one

theorem Inaccessible.collapse (h : Inaccessible M k) (prod : M.Product M.omegaOne (M.power M.omega) I)
    (graphs : M.sub A (M.power I)) : Small M k A :=
  (h.powers (small_product h.1.1 h.2.1 ⟨_,h.one,M.refl_bound _⟩
    (h.2.2.2 _ h.2.1) prod)).mono (sub_bound graphs)

theorem Inaccessible.iteration (h : Inaccessible M k) (names : Small M k B)
    (prod : M.Product M.omegaTwo B I) (graphs : M.sub A (M.power I)) : Small M k A :=
  (h.powers (small_product h.1.1 h.2.1 ⟨_,h.two,M.refl_bound _⟩ names prod)).mono
    (sub_bound graphs)

end IU13B1.Large
