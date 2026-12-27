import CyclicGroup1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}

theorem power_kernel (G : GroupCode M) (hp : M.mem p M.omega) :
    ∃ S, ∀ x, M.mem x S ↔ ∃ F, Powers G x F ∧ M.app F p = G.id := by
  obtain ⟨S,k⟩ := M.cut G.carrier (push M.empty (push G.id (push G.carrier
    (push M.omega (push G.mul (M.env p))))))
    (fun t => ∃ F, M.Map F (t 4) (t 3) ∧ M.atPair F (t 1) (t 2) ∧ M.atPair F (t 6) (t 2) ∧
      ∀ i j a b, M.mem i (t 4) → j = M.succ i → M.atPair F i a → M.atPair F j b →
        Ground.Mult M (t 5) a (t 0) b) (by unfold Ground.Mult; sets16410)
  change ∀ x, M.mem x S ↔ M.mem x G.carrier ∧ ∃ F, M.Map F M.omega G.carrier ∧
    M.atPair F M.empty G.id ∧ M.atPair F p G.id ∧ ∀ i j a b, M.mem i M.omega → j = M.succ i →
    M.atPair F i a → M.atPair F j b → Ground.Mult M G.mul a x b at k
  refine ⟨S,?_⟩
  intro x
  rw [k]
  constructor
  · rintro ⟨hx,F,m,t,z,w⟩
    refine ⟨F,⟨hx,m,map_at m t,?_⟩,map_at m z⟩
    intro i hi
    exact ((mult_iff G (m.2 _ hi).1 hx).mp
      (w _ _ _ _ hi rfl (m.2 _ hi).2 (m.2 _ (M.laws.infinity.1.2 _ hi)).2)).symm
  rintro ⟨F,u,z⟩
  refine ⟨u.base,F,u.map,u.zero ▸ (u.map.2 _ M.laws.infinity.1.1).2,z ▸ (u.map.2 _ hp).2,?_⟩
  rintro i _ a b hi rfl q t
  obtain rfl := map_at u.map q
  obtain rfl := map_at u.map t
  exact (mult_iff G (u.mem hi) u.base).mpr (u.step _ hi).symm

theorem cycle_killed (h : Abelian G) (hp : M.mem p M.omega) (c : GeneratedCycle G p) : Killed G p := by
  obtain ⟨x,F,_,u,t,_,v⟩ := c
  obtain ⟨S,k⟩ := power_kernel G hp
  have unit : G.prod G.id G.id = G.id := (G.unit_law _ G.unit_mem).1
  have init : M.mem G.id S := by
    obtain ⟨A,m,d⟩ := constant_graph M.omega G.unit_mem
    exact (k _).mpr ⟨A,⟨G.unit_mem,m,d _ M.laws.infinity.1.1,
      fun _ hi => by rw [d _ (M.laws.infinity.1.2 _ hi),d _ hi,unit]⟩,d _ hp⟩
  have step (y) (hy : M.mem y G.carrier) (b : M.mem y S) : M.mem (G.prod y x) S := by
    obtain ⟨K,r,j⟩ := (k _).mp b
    obtain ⟨l,m,e⟩ := zip_prod G r.map u.map
    apply (k _).mpr
    refine ⟨l,⟨product_mem G hy u.base,m,?_,?_⟩,?_⟩
    · rw [e _ M.laws.infinity.1.1,r.zero,u.zero,unit]
    · intro i hi
      rw [e _ (M.laws.infinity.1.2 _ hi),r.step _ hi,u.step _ hi,e _ hi]
      exact interchange h (r.mem hi) (u.mem hi) hy u.base
    rw [e _ hp,j,t,unit]
  intro y hy
  obtain ⟨i,hi,rfl⟩ := v _ hy
  exact (k _).mp (u.orbit init step _ (M.omega_ord.1 _ hp _ hi))

def VarietyReduction (M : ZFCModel.{0}) :=
  ∀ L, NontrivialSystem M L → ∃ p, NatPrime M p ∧ ExponentVariety M L p ∧
    ∃ H : GroupCode M, Satisfies H L ∧ Abelian H ∧ Killed H p ∧
      GeneratedCycle H p ∧ M.Equinum p H.carrier

theorem prime_coefficient (M : ZFCModel.{0}) : VarietyReduction M := by
  intro L h
  obtain ⟨p,j,k,G,x,F,u⟩ := exponent_choice h
  obtain ⟨D,z⟩ := cycle_set u
  obtain ⟨H,_,_,cycle,a⟩ := z.group
  have t := cycle_killed a j.1 cycle
  refine ⟨p,j,k,H,k H a t,a,t,cycle,?_⟩
  obtain ⟨x,F,_,v,_,inj,surj⟩ := cycle
  obtain ⟨f,m,q⟩ := restrict_graph v.map (M.omega_ord.1 _ j.1)
    (fun _ hi => v.mem (M.omega_ord.1 _ j.1 _ hi))
  refine ⟨f,m,fun i l hi hl e => inj _ _ hi hl ((q i hi).symm.trans (e.trans (q l hl))),?_⟩
  intro y hy
  obtain ⟨i,hi,y'⟩ := surj _ hy
  exact ⟨_,hi,(q _ hi).trans y'⟩

end IU1796.Lower
