import SINWordScan16410

/-! Addition of an internal ordinal offset, with an exact coded range and
disjoint decomposition of the endpoint ordinal. No assumption that the
model's finite ordinals are standard. This will be used to concatenate
weighted words and their actual allocation domains. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3700000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

structure NatOffset (M : ZFCModel.{0}) (n f : M.obj) : Prop where
  map : M.Map f M.omega M.omega
  start : M.app f M.empty = n
  step : ∀ i, M.mem i M.omega → M.app f (M.succ i) = M.succ (M.app f i)

theorem nat_offset_exists {n : M.obj} (hn : M.mem n M.omega) :
    ∃ f, NatOffset M n f := by
  obtain ⟨r,hr⟩ := M.relate M.omega M.omega (M.env M.omega) (fun s => s 1 = M.succ (s 0)) (by sets16410)
  obtain ⟨fm,read⟩ := Rel.map hr (fun i hi => ⟨M.succ i,M.laws.infinity.1.2 _ hi,rfl,fun _ _ h => h⟩)
  obtain ⟨p,pm,run⟩ := M.iterate fm hn
  exact ⟨p,pm,map_at pm run.1,fun i hi => (M.run_eval fm pm run i hi).trans (read _ (pm.2 i hi).1)⟩

private theorem offset_prefix {f n : M.obj} (F : NatOffset M n f) {k : M.obj}
    (hk : M.mem k M.omega) : M.sub n (M.app f k) := by
  have all : ∀ k, M.mem k M.omega → ∀ b, M.atPair f k b → M.sub n b := by
    refine M.induct (push f (M.env n)) (fun s => ∀ b, M.atPair (s 1) (s 0) b → M.sub (s 2) b)
      (by sets16410) ?_ ?_
    · intro b p
      have e := (map_at F.map p).symm.trans F.start
      subst b
      exact fun _ h => h
    · intro k hk ih b p
      change M.atPair f (M.succ k) b at p
      change M.sub n b
      have e := (map_at F.map p).symm.trans (F.step k hk)
      exact e.symm ▸ fun x hx => (M.mem_succ _ _).mpr (.inl (ih _ (F.map.2 k hk).2 x hx))
  exact all k hk _ (F.map.2 k hk).2

/-- The shifted copy of the complete initial segment k is precisely the
set difference app(f,k) \ n on the actual two internal ordinals. -/
theorem nat_offset_range {f n : M.obj} (F : NatOffset M n f) {k : M.obj}
    (hk : M.mem k M.omega) (x : M.obj) :
    (M.mem x (M.app f k) ∧ ¬M.mem x n) ↔
      ∃ j, M.mem j k ∧ M.atPair f j x := by
  let H k := ∀ b, M.atPair f k b → ∀ x, (M.mem x b ∧ ¬M.mem x n) ↔
    ∃ j, M.mem j k ∧ M.atPair f j x
  have all : ∀ k, M.mem k M.omega → H k := by
    refine M.induct (push f (M.env n))
      (fun s => ∀ b, M.atPair (s 1) (s 0) b → ∀ x, (M.mem x b ∧ ¬M.mem x (s 2)) ↔
        ∃ j, M.mem j (s 0) ∧ M.atPair (s 1) j x)
      (by sets16410) ?_ ?_
    · change H M.empty
      intro b h x
      have e := (map_at F.map h).symm.trans F.start
      subst b
      exact ⟨fun h => (h.2 h.1).elim,fun ⟨j,hj,_⟩ => (M.laws.empty_spec j hj).elim⟩
    · intro k hk ih
      change H k at ih
      change H (M.succ k)
      intro b p x
      have e := (map_at F.map p).symm.trans (F.step k hk)
      subst b
      have old := ih _ (F.map.2 k hk).2
      refine ⟨?_,?_⟩
      · rintro ⟨h,no⟩
        rcases (M.mem_succ _ _).mp h with h|rfl
        · obtain ⟨j,hj,jx⟩ := (old x).mp ⟨h,no⟩
          exact ⟨j,(M.mem_succ _ _).mpr (.inl hj),jx⟩
        · exact ⟨k,(M.mem_succ _ _).mpr (.inr rfl),(F.map.2 k hk).2⟩
      · rintro ⟨j,hj,jx⟩
        rcases (M.mem_succ _ _).mp hj with hj|rfl
        · obtain ⟨h,ne⟩ := (old x).mpr ⟨j,hj,jx⟩
          exact ⟨(M.mem_succ _ _).mpr (.inl h),ne⟩
        · have e := map_at F.map jx
          subst x
          exact ⟨(M.mem_succ _ _).mpr (.inr rfl),
            fun h => not_self M _ (offset_prefix F hk _ h)⟩
  exact all k hk _ (F.map.2 k hk).2 x

theorem nat_offset_disjoint {f n : M.obj} (F : NatOffset M n f) {k : M.obj}
    (hk : M.mem k M.omega) : ¬M.mem (M.app f k) n :=
  fun h => not_self M _ (offset_prefix F hk _ h)

theorem nat_offset_order {f n : M.obj} (F : NatOffset M n f) {i j : M.obj}
    (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    M.mem i j ↔ M.mem (M.app f i) (M.app f j) := by
  have fw {x y : M.obj} (hx : M.mem x M.omega) (hy : M.mem y M.omega) (h : M.mem x y) :
      M.mem (M.app f x) (M.app f y) :=
    ((nat_offset_range F hy _).mpr ⟨x,h,(F.map.2 x hx).2⟩).1
  refine ⟨fw hi hj,fun p => ?_⟩
  rcases M.omega_ord.2.2 _ _ hi hj with e|h|h
  · subst j
    exact (not_self M _ p).elim
  · exact h
  · have rev := fw hj hi h
    exact (not_self M _ (M.omega_ord.2.1 _ (F.map.2 i hi).1 _ rev _ p)).elim

theorem nat_offset_injective {f n : M.obj} (F : NatOffset M n f) : M.InjOn f M.omega := by
  intro x y hx hy e
  rcases M.omega_ord.2.2 _ _ hx hy with h|h|h
  · exact h
  · exact (not_self M _ (e ▸ (nat_offset_order F hx hy).mp h)).elim
  · exact (not_self M _ (e ▸ (nat_offset_order F hy hx).mp h)).elim

theorem nat_offset_partition {f n : M.obj} (F : NatOffset M n f) {k : M.obj}
    (hk : M.mem k M.omega) (x : M.obj) :
    M.mem x (M.app f k) ↔ M.mem x n ∨ ∃ j, M.mem j k ∧ M.atPair f j x := by
  constructor
  · intro xF
    by_cases xn : M.mem x n
    · exact .inl xn
    · exact .inr ((nat_offset_range F hk x).mp ⟨xF,xn⟩)
  · rintro (xn|r)
    · exact offset_prefix F hk _ xn
    · exact ((nat_offset_range F hk x).mpr r).1

end IU16410.SINMetric

#print axioms IU16410.SINMetric.nat_offset_exists
#print axioms IU16410.SINMetric.nat_offset_range
#print axioms IU16410.SINMetric.nat_offset_order
#print axioms IU16410.SINMetric.nat_offset_injective
#print axioms IU16410.SINMetric.nat_offset_partition
