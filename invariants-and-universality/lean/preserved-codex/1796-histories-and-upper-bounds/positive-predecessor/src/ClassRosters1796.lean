import LawsOnCopies1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

def Commutes (M : ZFCModel.{0}) (A m : M.obj) :=
  ∀ x y z, M.mem x A → M.mem y A → Mult M m x y z → Mult M m y x z

theorem commutes_iff : Commutes M G.carrier G.mul ↔ Abelian G := by
  constructor
  · intro h x y hx hy
    exact ((mult_iff G hy hx).mp (h x y _ hx hy ((mult_iff G hx hy).mpr rfl))).symm
  · intro h x y z hx hy u
    exact (mult_iff G hy hx).mpr ((h y x hy hx).trans ((mult_iff G hx hy).mp u))

def Components (M : ZFCModel.{0}) (z A m e i d : M.obj) :=
  ∃ a b c, a = M.ordered A e ∧ b = M.ordered a i ∧ c = M.ordered m d ∧ z = M.ordered b c

theorem components_iff {z A m e i d : M.obj} :
    Components M z A m e i d ↔ z = tuple M A m e i d :=
  ⟨fun ⟨_,_,_,rfl,rfl,rfl,h⟩ => h,fun h => ⟨_,_,_,rfl,rfl,rfl,h⟩⟩

def AbelianRoster (M : ZFCModel.{0}) (Z B : M.obj) :=
  M.sub B Z ∧ ∀ (H : GroupCode M) d, M.mem (diagram H d) B ↔ M.mem (diagram H d) Z ∧ Abelian H

def LawRoster (M : ZFCModel.{0}) (Z W V : M.obj) :=
  M.sub V Z ∧ ∀ (H : GroupCode M) d,
    M.mem (diagram H d) V ↔ M.mem (diagram H d) Z ∧ Satisfies H W

theorem abelian_roster (M : ZFCModel.{0}) (Z : M.obj) : ∃ B, AbelianRoster M Z B := by
  obtain ⟨B,c⟩ := M.cut Z (M.env Z) (fun s => ∃ A m e i d, Components M (s 0) A m e i d ∧
    Commutes M A m) (by unfold Components Commutes Mult; sets16410)
  refine ⟨B,fun _ h => ((c _).mp h).1,fun H d => ⟨?_,?_⟩⟩
  · intro hit
    obtain ⟨hz,_,_,_,_,_,eq,comm⟩ := (c _).mp hit
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp eq)
    exact ⟨hz,(commutes_iff H).mp comm⟩
  · rintro ⟨hz,h⟩
    exact (c _).mpr ⟨hz,H.carrier,H.mul,H.id,H.inv,d,components_iff.mpr rfl,(commutes_iff H).mpr h⟩

theorem law_roster (M : ZFCModel.{0}) (Z W : M.obj) : ∃ V, LawRoster M Z W V := by
  obtain ⟨V,c⟩ := M.cut Z (push M.empty (push M.omega (M.env W)))
    (fun s => ∃ A m e i d, Components M (s 0) A m e i d ∧ WordRules M (s 1) (s 2) (s 3) A m e i)
    (by
      unfold Components
      repeat first | apply dWordRules | apply D.some | apply D.both | apply D.orderedEq)
  refine ⟨V,fun _ h => ((c _).mp h).1,fun H d => ⟨?_,?_⟩⟩
  · intro hit
    obtain ⟨hz,_,_,_,_,_,eq,u⟩ := (c _).mp hit
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp eq)
    exact ⟨hz,(word_rules_iff H).mp u⟩
  · rintro ⟨hz,h⟩
    exact (c _).mpr ⟨hz,H.carrier,H.mul,H.id,H.inv,d,components_iff.mpr rfl,(word_rules_iff H).mpr h⟩

/-- A countable internal basis at the identity is recovered from the
    common rational chart, with the ball attached at each index. -/
theorem index_balls {Q d w P F : M.obj} (q : Fractions M Q)
    (E : M.Map w M.omega Q) (onto : M.Onto w M.omega Q)
    (g : LeftGauge G t d) (p : M.Product G.carrier Q P) (m : M.Map F P t)
    (r : ExactBalls G d F) :
    ∃ b, M.Map b M.omega t ∧
      (∀ j, M.mem j M.omega → M.app b j = M.app F (M.ordered G.id (M.app w j))) ∧
      (∀ j, M.mem j M.omega → M.mem G.id (M.app b j)) ∧
      ∀ U, Neighborhood G t U → ∃ j, M.mem j M.omega ∧ M.sub (M.app b j) U := by
  obtain ⟨A,a⟩ := M.relate M.omega t (push w (push G.id (M.env F)))
    (fun s => ∃ u z, M.atPair (s 2) (s 0) u ∧ z = M.ordered (s 3) u ∧ M.atPair (s 4) z (s 1))
    (by sets16410)
  change M.Rel M.omega t A (fun j V => ∃ u z, M.atPair w j u ∧ z = M.ordered G.id u ∧
    M.atPair F z V) at a
  obtain ⟨b,hb,c⟩ := ZFCModel.select a (fun j hj => by
    have z := m.2 _ (prod_hit p G.unit_mem (E.2 _ hj).1)
    exact ⟨_,z.1,_,_,(E.2 _ hj).2,rfl,z.2⟩)
  have read (j) (hj : M.mem j M.omega) :
      M.app b j = M.app F (M.ordered G.id (M.app w j)) := by
    obtain ⟨u,_,e,rfl,v⟩ := c _ hj
    rw [map_at E e,map_at m v]
  refine ⟨b,hb,read,?_,?_⟩
  · intro j hj
    obtain ⟨s,e⟩ := (q _).mp (E.2 _ hj).1
    rw [read _ hj,← e]
    exact (r _ G.unit_mem s _).mpr ⟨G.unit_mem,g.diag _ G.unit_mem s⟩
  · intro U u
    obtain ⟨s,sub⟩ := g.basis _ G.unit_mem _ u.1 u.2
    obtain ⟨j,hj,e⟩ := onto _ (q.has s)
    refine ⟨j,hj,?_⟩
    rw [read _ hj,e]
    intro y hy
    obtain ⟨h,x⟩ := (r _ G.unit_mem s y).mp hy
    exact sub y h x

end IU1796.Ground
