import GroupPowers1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}
variable {G H : GroupCode M} {x y z p q n m i j a b D L F K : M.obj}

/-- Addition of i and multiplication by i via the defining Peano recursions. -/
structure Shift (M : ZFCModel.{0}) (i a : M.obj) : Prop where
  map : M.Map a M.omega M.omega
  start : M.app a M.empty = i
  step : ∀ j, M.mem j M.omega → M.app a (M.succ j) = M.succ (M.app a j)

structure Multiples (M : ZFCModel.{0}) (i a b : M.obj) : Prop where
  add : Shift M i a
  map : M.Map b M.omega M.omega
  start : M.app b M.empty = M.empty
  step : ∀ j, M.mem j M.omega → M.app b (M.succ j) = M.app a (M.app b j)

theorem multiples (hi : M.mem i M.omega) : ∃ a b, Multiples M i a b := by
  obtain ⟨R,r⟩ := M.relate M.omega M.omega (M.env i) (fun v => v 1 = M.succ (v 0))
    (by sets16410)
  change M.Rel M.omega M.omega R (fun x y => y = M.succ x) at r
  obtain ⟨f,g,h⟩ := ZFCModel.select r (fun _ hx => ⟨_,M.laws.infinity.1.2 _ hx,rfl⟩)
  obtain ⟨a,u,v⟩ := M.iterate g hi
  obtain ⟨b,t,k⟩ := M.iterate u M.laws.infinity.1.1
  exact ⟨a,b,⟨u,map_at u v.1,fun _ hj => (M.run_eval g u v _ hj).trans (h _ (u.2 _ hj).1)⟩,
    t,map_at t k.1,M.run_eval u t k⟩

/-- p > 1 and no two positive proper factors multiply to p. -/
def NatPrime (M : ZFCModel.{0}) (p : M.obj) :=
  M.mem p M.omega ∧ M.mem M.one p ∧
  ∀ i j, M.mem i p → M.mem j p → i ≠ M.empty → j ≠ M.empty →
    ∀ a b, Multiples M i a b → M.app b j ≠ p

theorem prime_two (M : ZFCModel.{0}) : NatPrime M M.two := by
  refine ⟨two_nat M,one_two M,?_⟩
  intro i j hi hj ni nj a b m
  obtain rfl := (two_cases hi).resolve_left ni
  obtain rfl := (two_cases hj).resolve_left nj
  have e : M.app b M.one = M.one :=
    (m.step _ M.laws.infinity.1.1).trans (by rw [m.start,m.add.start])
  rw [e]
  exact fun f => not_self _ _ (show M.mem M.two M.two by exact (show M.one = M.two from f) ▸ one_two M)

theorem Powers.shift (u : Powers G x F) (hi : M.mem i M.omega) (v : Shift M i a) :
    ∀ j, M.mem j M.omega → M.app F (M.app a j) = G.prod (M.app F i) (M.app F j) := by
  let code (j : M.obj) := ∀ l r z, M.atPair a j l → M.atPair F l r → M.atPair F j z →
    Ground.Mult M G.mul (M.app F i) z r
  have read (j) (hj : M.mem j M.omega) :
      code j ↔ M.app F (M.app a j) = G.prod (M.app F i) (M.app F j) := by
    refine ⟨fun h => ((mult_iff G (u.mem hi) (u.mem hj)).mp (h _ _ _ (v.map.2 _ hj).2
      (u.map.2 _ (v.map.2 _ hj).1).2 (u.map.2 _ hj).2)).symm,?_⟩
    intro h l r z p k b
    obtain rfl := map_at v.map p
    obtain rfl := map_at u.map k
    obtain rfl := map_at u.map b
    exact (mult_iff G (u.mem hi) (u.mem hj)).mpr h.symm
  have all : ∀ j, M.mem j M.omega → code j := by
    refine M.induct (push a (push F (push G.mul (M.env (M.app F i)))))
      (fun t => ∀ l r z, M.atPair (t 1) (t 0) l → M.atPair (t 2) l r → M.atPair (t 2) (t 0) z →
        Ground.Mult M (t 3) (t 4) z r) (by unfold Ground.Mult; sets16410) ?_ ?_
    · apply (read _ M.laws.infinity.1.1).mpr
      rw [v.start,u.zero]
      exact (G.unit_law _ (u.mem hi)).2.symm
    intro j hj h
    apply (read _ (M.laws.infinity.1.2 _ hj)).mpr
    rw [v.step _ hj,u.step _ (v.map.2 _ hj).1,u.step _ hj,(read _ hj).mp h,
      group_assoc G (u.mem hi) (u.mem hj) u.base]
  exact fun _ hj => (read _ hj).mp (all _ hj)

end IU1796.Lower
