import IU13BNativeGameTreePrefix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

/-- Adjacent inclusion in one model-coded family implies inclusion at
all internal finite distances, not just externally standard depths. -/
theorem native_omega_nested {A g : M.obj} (gm : M.Map g M.omega A)
    (step : ∀ n, M.mem n M.omega → M.sub (M.app g n) (M.app g (M.succ n))) :
    ∀ n m, M.mem m M.omega → M.mem n m → M.sub (M.app g n) (M.app g m) := by
  have h : ∀ m, M.mem m M.omega → ∀ n a b, M.mem n m →
      M.atPair g n a → M.atPair g m b → M.sub a b := by
    refine M.induct (M.env g)
      (fun s => ∀ n a b, M.mem n (s 0) → M.atPair (s 1) n a →
        M.atPair (s 1) (s 0) b → M.sub a b)
      (by sets16410) ?_ ?_
    · intro n _ _ hn
      exact (M.laws.empty_spec n hn).elim
    intro m mw ih n a b hn na mb
    have bv := map_at gm mb
    have bst := step m mw
    rcases (M.mem_succ _ _).mp hn with v|rfl
    · exact fun z za => bv ▸ bst _ (ih _ _ _ v na (gm.2 _ mw).2 _ za)
    · exact fun z za => bv ▸ bst _ ((map_at gm na).symm ▸ za)
  exact fun n m mw nm => h m mw n _ _ nm (gm.2 _ (M.omega_ord.1 _ mw _ nm)).2 (gm.2 _ mw).2

theorem native_omega_strict_cofinal {g : M.obj} (gm : M.Map g M.omega M.omega)
    (step : ∀ n, M.mem n M.omega → M.mem (M.app g n) (M.app g (M.succ n))) :
    ∀ n, M.mem n M.omega → ∃ m, M.mem m M.omega ∧ M.mem n (M.app g m) := by
  have bound : ∀ n, M.mem n M.omega → ∀ a, M.atPair g n a → n = a ∨ M.mem n a := by
    refine M.induct (M.env g)
      (fun s => ∀ a, M.atPair (s 1) (s 0) a → s 0 = a ∨ M.mem (s 0) a)
      (by sets16410) ?_ ?_
    · intro a ha
      have aw := (pair_domain gm ha).2
      rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 aw with e|s|s
      · exact .inl e
      · exact .inr s
      · exact (M.laws.empty_spec _ s).elim
    intro n nw ih a h
    change M.atPair g (M.succ n) a at h
    change M.succ n = a ∨ M.mem (M.succ n) a
    have nw' := M.laws.infinity.1.2 _ nw
    have av := map_at gm h
    have big := (pair_domain gm h).2
    have ni : M.mem n a := by
      rcases ih _ (gm.2 _ nw).2 with eq|lt
      · have eq' : n = M.app g n := eq
        simpa only [av, ←eq'] using step n nw
      · exact (ord_mem M.omega_ord big).1 _ (av ▸ step _ nw) _ lt
    rcases M.omega_ord.2.2 _ _ nw' big with eq|lt|gt
    · exact .inl eq
    · exact .inr lt
    · rcases (M.mem_succ _ _).mp gt with an|eq
      · exact (not_self M _ ((ord_mem M.omega_ord nw).1 _ an _ ni)).elim
      · exact (not_self M _ (eq ▸ ni)).elim
  intro n nw
  have nw' := M.laws.infinity.1.2 _ nw
  rcases bound n nw _ (gm.2 _ nw).2 with eq|lt
  · refine ⟨M.succ n,nw',?_⟩
    simpa only [←eq] using step n nw
  · exact ⟨n,nw,lt⟩

/-- The union of an actual nested series of binary prefixes is one
model real, agreeing on every recorded internal length. -/
theorem native_omega_bits_union {g G d : M.obj} (gm : M.Map g M.omega G)
    (dm : M.Map d M.omega M.omega)
    (good : ∀ n, M.mem n M.omega → M.sub (M.app g n) (M.app d n))
    (step : ∀ n, M.mem n M.omega →
      BitsAt M (M.app g (M.succ n)) (M.app d n) (M.app g n))
    (inc : ∀ n, M.mem n M.omega → M.mem (M.app d n) (M.app d (M.succ n))) :
    ∃ a, real M a ∧ ∀ n, M.mem n M.omega → BitsAt M a (M.app d n) (M.app g n) := by
  have agreement : ∀ m, M.mem m M.omega → ∀ n i a u v,
      M.mem n m → M.atPair d n a → M.atPair g n u → M.atPair g m v →
      M.mem i a → (M.mem i u ↔ M.mem i v) := by
    refine M.induct (push d (M.env g))
      (fun s => ∀ n i a u v, M.mem n (s 0) → M.atPair (s 1) n a →
        M.atPair (s 2) n u → M.atPair (s 2) (s 0) v →
        M.mem i a → (M.mem i u ↔ M.mem i v)) (by sets16410) ?_ ?_
    · intro n _ _ _ _ hn
      exact (M.laws.empty_spec n hn).elim
    intro m mw ih n i a u v hn dn gn gv ia
    have vv := map_at gm gv
    have adj := step m mw
    rcases (M.mem_succ _ _).mp hn with t|rfl
    · have aa := map_at dm dn
      have ds := native_omega_nested dm
        (fun k kw => (ord_mem M.omega_ord ((dm.2 _ (M.laws.infinity.1.2 _ kw)).1)).1 _ (inc _ kw))
        _ _ mw t
      exact (ih _ _ _ _ _ t dn gn (gm.2 _ mw).2 ia).trans (vv ▸ adj.2 _ (ds _ (aa ▸ ia)))
    · rw [←map_at dm dn] at ia
      rw [←map_at gm gn,←vv]
      exact adj.2 _ ia
  obtain ⟨a,h⟩ := M.cut M.omega (push g (M.env M.omega))
    (fun s => ∃ n u, M.mem n (s 2) ∧ M.atPair (s 1) n u ∧ M.mem (s 0) u) (by sets16410)
  change ∀ i, M.mem i a ↔ M.mem i M.omega ∧
    ∃ n u, M.mem n M.omega ∧ M.atPair g n u ∧ M.mem i u at h
  refine ⟨a,(M.laws.power_spec _ _).mpr (fun _ v => ((h _).mp v).1),?_⟩
  intro n nw
  refine ⟨good _ nw,?_⟩
  intro i in'
  constructor
  · intro im
    exact (h i).mpr ⟨M.omega_ord.1 _ (dm.2 _ nw).1 _ in',_,_,nw,(gm.2 _ nw).2,im⟩
  · intro im
    obtain ⟨_,m,u,mw,gm',im'⟩ := (h i).mp im
    rcases M.omega_ord.2.2 _ _ nw mw with rfl|nm|mn
    · exact (map_at gm gm') ▸ im'
    · exact (agreement m mw n i _ _ _ nm (dm.2 _ nw).2 (gm.2 _ nw).2 gm' in').mpr im'
    · exact native_omega_nested gm (fun k kw => fun z gz =>
        ((step k kw).2 _ ((step k kw).1 _ gz)).mp gz) _ _ nw mn _ ((map_at gm gm') ▸ im')

end IU13B1.NativeProjection

