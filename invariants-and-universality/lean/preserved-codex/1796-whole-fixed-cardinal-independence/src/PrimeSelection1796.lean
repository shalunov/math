import InternalArithmetic1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}

theorem Powers.multiple (u : Powers G x F) (hi : M.mem i M.omega) (m : Multiples M i a b)
    (v : Powers G (M.app F i) K) :
    ∀ j, M.mem j M.omega → M.app F (M.app b j) = M.app K j := by
  let code (j : M.obj) := ∀ y z, M.atPair b j y → M.atPair K j z → M.atPair F y z
  have read (j) (hj : M.mem j M.omega) :
      code j ↔ M.app F (M.app b j) = M.app K j := by
    refine ⟨fun h => map_at u.map (h _ _ (m.map.2 _ hj).2 (v.map.2 _ hj).2),?_⟩
    intro h y z l e
    obtain rfl := map_at m.map l
    obtain rfl := map_at v.map e
    exact h ▸ (u.map.2 _ (m.map.2 _ hj).1).2
  have all : ∀ j, M.mem j M.omega → code j := by
    refine M.induct (push b (push K (M.env F)))
      (fun r => ∀ y z, M.atPair (r 1) (r 0) y → M.atPair (r 2) (r 0) z → M.atPair (r 3) y z)
      (by sets16410) ?_ ?_
    · apply (read _ M.laws.infinity.1.1).mpr
      rw [m.start,u.zero,v.zero]
    intro j hj h
    apply (read _ (M.laws.infinity.1.2 _ hj)).mpr
    rw [m.step _ hj,u.shift hi m.add _ (m.map.2 _ hj).1,(read _ hj).mp h,v.step _ hj]
    exact (v.comm v.base rfl _ hj).symm
  exact fun _ hj => (read _ hj).mp (all _ hj)

def ReturnTime (G : GroupCode M) (p : M.obj) :=
  p ≠ M.empty ∧ ∃ x F, x ≠ G.id ∧ Powers G x F ∧ M.app F p = G.id

theorem return_set (G : GroupCode M) :
    ∃ S, ∀ p, M.mem p S ↔ M.mem p M.omega ∧ ReturnTime G p := by
  obtain ⟨S,k⟩ := M.cut M.omega (push M.empty (push G.id (push G.carrier (push M.omega (M.env G.mul)))))
    (fun t => t 0 ≠ t 1 ∧ ∃ x F, x ≠ t 2 ∧ M.mem x (t 3) ∧ M.Map F (t 4) (t 3) ∧
      M.atPair F (t 1) (t 2) ∧ M.atPair F (t 0) (t 2) ∧
      ∀ i j a b, M.mem i (t 4) → j = M.succ i → M.atPair F i a → M.atPair F j b →
        Ground.Mult M (t 5) a x b) (by unfold Ground.Mult; sets16410)
  change ∀ p, M.mem p S ↔ M.mem p M.omega ∧ p ≠ M.empty ∧ ∃ x F, x ≠ G.id ∧ M.mem x G.carrier ∧
    M.Map F M.omega G.carrier ∧ M.atPair F M.empty G.id ∧ M.atPair F p G.id ∧
    ∀ i j a b, M.mem i M.omega → j = M.succ i → M.atPair F i a → M.atPair F j b →
      Ground.Mult M G.mul a x b at k
  refine ⟨S,?_⟩
  intro p
  rw [k]
  constructor
  · rintro ⟨hp,n,x,F,r,hx,m,t,z,w⟩
    refine ⟨hp,n,x,F,r,⟨hx,m,map_at m t,?_⟩,map_at m z⟩
    intro i hi
    exact ((mult_iff G (m.2 _ hi).1 hx).mp
      (w _ _ _ _ hi rfl (m.2 _ hi).2 (m.2 _ (M.laws.infinity.1.2 _ hi)).2)).symm
  rintro ⟨hp,n,x,F,r,u,z⟩
  refine ⟨hp,n,x,F,r,u.base,u.map,u.zero ▸ (u.map.2 _ M.laws.infinity.1.1).2,
    z ▸ (u.map.2 _ hp).2,?_⟩
  rintro i _ a b hi rfl q t
  obtain rfl := map_at u.map q
  obtain rfl := map_at u.map t
  exact (mult_iff G (u.mem hi) u.base).mpr (u.step _ hi).symm

structure FirstReturn (G : GroupCode M) (x F p : M.obj) : Prop extends Powers G x F where
  ne : x ≠ G.id
  nat : M.mem p M.omega
  nz : p ≠ M.empty
  ret : M.app F p = G.id
  min : ∀ i, M.mem i p → ¬ ReturnTime G i

theorem select_period (G : GroupCode M) :
    (∃ x F p, FirstReturn G x F p) ∨ ∀ p, M.mem p M.omega → ¬ ReturnTime G p := by
  obtain ⟨S,r⟩ := return_set G
  by_cases h : S = M.empty
  · exact .inr fun i hi v => M.laws.empty_spec _ (h ▸ (r _).mpr ⟨hi,v⟩)
  obtain ⟨p,hp,u⟩ := M.laws.foundation _ h
  obtain ⟨a,b,x,F,t,v,w⟩ := (r _).mp hp
  exact .inl ⟨x,F,p,v,t,a,b,w,fun i hi e => u i hi ((r _).mpr ⟨M.omega_ord.1 _ a _ hi,e⟩)⟩

end IU1796.Lower
