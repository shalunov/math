import PrimeSelection1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}

theorem nat_pos (hi : M.mem i M.omega) (u : i ≠ M.empty) : M.mem M.empty i := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hi with e|e|e
  · exact (u e.symm).elim
  · exact e
  exact (M.laws.empty_spec _ e).elim

theorem step_le (hi : M.mem i M.omega) (hj : M.mem j M.omega) (h : M.mem i j) :
    M.mem (M.succ i) j ∨ M.succ i = j := by
  rcases M.omega_ord.2.2 _ _ (M.laws.infinity.1.2 _ hi) hj with e|e|e
  · exact .inr e
  · exact .inl e
  rcases (M.mem_succ _ _).mp e with e|rfl
  · exact (not_self _ _ (M.omega_ord.2.1 _ hj _ h _ e)).elim
  exact (not_self _ _ h).elim

theorem FirstReturn.prime (h : FirstReturn G x F p) : NatPrime M p := by
  refine ⟨h.nat,?_,?_⟩
  · rcases step_le M.laws.infinity.1.1 h.nat (nat_pos h.nat h.nz) with k|k
    · exact k
    exact (h.ne (h.first.symm.trans ((congrArg (M.app F) k).trans h.ret))).elim
  intro i j hi hj ni nj a b m q
  have i' := M.omega_ord.1 _ h.nat _ hi
  obtain ⟨K,v⟩ := powers G (h.toPowers.mem i')
  have l := h.multiple i' m v j (M.omega_ord.1 _ h.nat _ hj)
  rw [q,h.ret] at l
  exact h.min j hj ⟨nj,_,_,fun e => h.min i hi ⟨ni,x,F,h.ne,h.toPowers,e⟩,v,l.symm⟩

theorem Powers.inj (u : Powers G x F) (d : M.sub D M.omega) (t : ∀ i, M.mem (M.succ i) D → M.mem i D)
    (k : ∀ i, M.mem i D → M.app F i = G.id → i = M.empty) : M.InjOn F D := by
  have all : ∀ i, M.mem i M.omega → M.mem i D → ∀ j a, M.mem j D →
      M.atPair F i a → M.atPair F j a → i = j := by
    refine M.induct (push D (M.env F))
      (fun w => M.mem (w 0) (w 1) → ∀ j a, M.mem j (w 1) →
        M.atPair (w 2) (w 0) a → M.atPair (w 2) j a → w 0 = j) (by sets16410) ?_ ?_
    · intro _ j a hj e f
      exact (k _ hj ((map_at u.map f).trans ((map_at u.map e).symm.trans u.zero))).symm
    intro i hi ih h j a hj e f
    have eq : M.app F (M.succ i) = M.app F j := (map_at u.map e).trans (map_at u.map f).symm
    rcases M.pred _ (d _ hj) with rfl|⟨j,hj',rfl⟩
    · exact k _ h (eq.trans u.zero)
    rw [u.step _ hi,u.step _ hj'] at eq
    have l := congrArg (fun y => G.prod y (G.inverse x)) eq
    rw [drop_inverse G (u.mem hi) u.base,drop_inverse G (u.mem hj') u.base] at l
    exact congrArg M.succ (ih (t _ h) _ _ (t _ hj) (u.map.2 _ hi).2 (l.symm ▸ (u.map.2 _ hj').2))
  exact fun i j hi hj e => all i (d _ hi) hi j _ hj (u.map.2 _ (d _ hi)).2
    (e.symm ▸ (u.map.2 _ (d _ hj)).2)

theorem FirstReturn.injective (h : FirstReturn G x F p) : M.InjOn F p :=
  h.toPowers.inj (M.omega_ord.1 _ h.nat)
    (fun _ hi => M.omega_ord.2.1 _ h.nat _ hi _ ((M.mem_succ _ _).mpr (.inr rfl)))
    (fun i hi e => byContradiction fun n => h.min i hi ⟨n,x,F,h.ne,h.toPowers,e⟩)

end IU1796.Lower
