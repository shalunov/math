import IU4101FrozenAncestors

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4102.Native Classical
noncomputable section
namespace IU4101TreeActionCompose
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 75000000
set_option maxRecDepth 18000

def applyAt (U i k : M.obj) := read M (read M U i) k

theorem apply_at_read {a U i k : M.obj} (p : SlotBank M.omega a U)
    (ia : M.mem i a) (kw : M.mem k M.omega) :
    IU4102.rel U i k (applyAt U i k) := by
  obtain ⟨q,iq⟩ := IU4103.total p.family ia
  refine ⟨q,iq,?_⟩
  rw [applyAt,read_old p.family iq]
  exact legal_read_old (IU4103.typed p.family iq).2.1 kw

def row (P Q i : M.obj) := graphSet M.omega (fun k => applyAt Q i (applyAt P i k))

theorem row_code {P Q i : Γ → M.obj} (dp : V A P) (dq : V A Q) (di : V A i) :
    V A (fun t => row (P t) (Q t) (i t)) :=
  graphSet_code (V.const M.omega) ((dq.up.rd di.up).rd ((dp.up.rd di.up).rd (V.last A)))

def compose (a P Q : M.obj) := graphSet a (row P Q)

/-- The actual same-rank physical actions compose preserving every
parent edge and its converse, with original internal graph domains. -/
theorem actual_compose {a L W P Q : M.obj}
    (hp : TreeAction M.omega a L W P) (hq : TreeAction M.omega a L W Q) :
    let R := compose a P Q
    TreeAction M.omega a L W R ∧
    ∀ i k l, IU4102.rel R i k l ↔ ∃ j, IU4102.rel P i k j ∧ IU4102.rel Q i j l := by
  dsimp only
  have rowdata (i : M.obj) (ia : M.mem i a) :
      SlotPermutation M.omega (row P Q i) ∧
      ∀ k l, IU4102.val (row P Q i) k l ↔ ∃ j, IU4102.rel P i k j ∧ IU4102.rel Q i j l := by
    have v (k : M.obj) (kw : M.mem k M.omega) :=
      apply_at_read hq.toSlotBank ia (hp.types (apply_at_read hp.toSlotBank ia kw)).2.2
    obtain ⟨g,ev⟩ := built_graph M.omega (P:=IU4102.el M.omega)
      (((V.const Q).rd (V.const i)).rd (((V.const P).rd (V.const i)).rd (V.root M)))
      (fun k kw => (hq.types (v k kw)).2.2)
    have r (k l : M.obj) : IU4102.val (row P Q i) k l ↔
        ∃ j, IU4102.rel P i k j ∧ IU4102.rel Q i j l := by
      have fits : IU4102.val (row P Q i) k l ↔ M.mem k M.omega ∧ l = applyAt Q i (applyAt P i k) := ev k l
      rw [fits]
      constructor
      · rintro ⟨kw,rfl⟩
        exact ⟨_,apply_at_read hp.toSlotBank ia kw,v k kw⟩
      · rintro ⟨j,kj,jl⟩
        have kw := (hp.types kj).2.1
        have e := hp.single kj (apply_at_read hp.toSlotBank ia kw)
        subst j
        exact ⟨kw,hq.single jl (v k kw)⟩
    refine ⟨⟨g,?_,?_⟩,r⟩
    · intro k l j kj lj
      obtain ⟨m,km,mj⟩ := (r k j).mp kj
      obtain ⟨n,ln,nj⟩ := (r l j).mp lj
      have e := hq.distinct mj nj
      subst n
      exact hp.distinct km ln
    · intro l lw
      obtain ⟨j,jl⟩ := hq.ontoAt ia lw
      obtain ⟨k,kj⟩ := hp.ontoAt ia (hq.types jl).2.1
      exact ⟨k,(r k l).mpr ⟨j,kj,jl⟩⟩
  obtain ⟨g,ev⟩ := built_graph a (row_code (V.const P) (V.const Q) (V.root M))
    (fun i ia => (rowdata i ia).1)
  have cross (i k l : M.obj) : IU4102.rel (compose a P Q) i k l ↔
      ∃ j, IU4102.rel P i k j ∧ IU4102.rel Q i j l := by
    constructor
    · rintro ⟨v,iv,kl⟩
      obtain ⟨ia,rfl⟩ := (ev _ _).mp iv
      exact ((rowdata i ia).2 k l).mp kl
    · rintro ⟨j,kj,jl⟩
      have ia := (hp.types kj).1
      exact ⟨_,(ev _ _).mpr ⟨ia,rfl⟩,((rowdata i ia).2 _ _).mpr ⟨j,kj,jl⟩⟩
  refine ⟨⟨⟨g⟩,?_⟩,cross⟩
  intro i j k l m n kl mn
  obtain ⟨r,kr,rl⟩ := (cross _ _ _).mp kl
  obtain ⟨t,mt,tn⟩ := (cross _ _ _).mp mn
  exact (hp.parent i j k r m t kr mt).trans (hq.parent i j r l t n rl tn)

end IU4101TreeActionCompose
