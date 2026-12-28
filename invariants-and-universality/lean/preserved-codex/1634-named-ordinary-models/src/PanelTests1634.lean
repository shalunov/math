import PanelFamily1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

variable {L N : ZFSet.{u}}

structure Duo (M D X L N : ZFSet.{u}) : Prop where
  cells : Ranked M X
  bans : L ∈ M
  signs : N ∈ M
  neg : BoundedRows M omega D X L
  pos : BoundedRows M omega D X N
  safe : ∀ p ∈ D, ∀ z ∈ X, pair p z ∈ L → pair p z ∈ N → False

theorem Duo.flip (h : Duo M D X L N) : Duo M D X N L :=
  ⟨h.cells,h.signs,h.bans,h.pos,h.neg,fun p i z j l n => h.safe p i z j n l⟩

include B in
theorem BoundedRows.up (s : StepBound M a b) (h : BoundedRows M a D X L) :
    BoundedRows M b D X L := by
  intro i j
  obtain ⟨A,m,u,k,l⟩ := h i j
  exact ⟨_,m,u,B.compose m s.mem k (s.smaller B).2,l⟩

include B in
theorem Duo.tests (s : StepBound M omega a) (h : Duo M D X L N) :
    Tests M a D X L N :=
  ⟨h.cells,h.bans,h.signs,h.neg.up B s,h.pos,h.safe⟩

include B in
theorem Duo.both (s : StepBound M omega a) (dm : D ∈ M) (h : Duo M D X L N) :
    ∃ Y A R, Tests M a D Y A R ∧ ∀ p ∈ D, ∀ q ∈ D,
      Dispute X L N p q ∨ Dispute X L N q p → Dispute Y A R p q := by
  obtain ⟨w,g⟩ := (h.tests B s).combine B (s.square B) dm (h.flip.tests B s)
  refine ⟨_,_,_,w,?_⟩
  intro p i q j u
  apply g _ i _ j
  exact u.imp id (fun ⟨z,t,l,n⟩ => ⟨z,t,n,l⟩)

def EdgeChoice (M p z : ZFSet.{u}) (t : Bool) :=
  ∃ q ∈ M, ∃ d ∈ M, ∃ e ∈ M, ∃ r ∈ M, PartsG M p q d e r ∧
    (∃ x ∈ M, ∃ y ∈ M, z = pair x y ∧ x ∈ d ∧ y ∈ d) ∧ (if t then z ∈ e else z ∉ e)

include B in
theorem edge_choice_iff (T : GPanel C) {t : Bool} :
    EdgeChoice M T.code z t ↔ z ∈ prod T.d T.d ∧ (if t then z ∈ T.e else z ∉ T.e) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,k,⟨_,_,_,_,rfl,m,n⟩,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj (show GData T.base T.d T.e T.r = _ from partsG_eq k)
    exact ⟨pair_mem_prod.mpr ⟨m,n⟩,h⟩
  rintro ⟨i,h⟩
  obtain ⟨x,m,y,n,rfl⟩ := mem_prod.mp i
  exact ⟨_,T.view.base_mem,_,T.view.dom,_,T.view.edges,_,T.view.entries.1,T.view.pieces B,
    ⟨_,B.transitive T.view.dom m,_,B.transitive T.view.dom n,rfl,m,n⟩,h⟩

include B v in
theorem edge_duo (dm : D ∈ M) (h : PanelFamily C D) :
    let test := fun t => relation D (prod b b) (fun p z => EdgeChoice M p z t)
    Duo M D (prod b b) (test false) (test true) := by
  let test := fun t => relation D (prod b b) (fun p z => EdgeChoice M p z t)
  have w := Ranked.mul B (v.bc B).1 (v.bc B).1
  have k (t) : BoundedRows M omega D (prod b b) (test t) := by
    intro p i
    obtain ⟨T,rfl⟩ := h _ i
    have k := (T.size B v).times B (T.size B v) B.omega_square
    refine ⟨_,k.1,?_,k.2,fun _ _ n => ((edge_choice_iff B T).mp (rel_mem.mp n).2.2).1⟩
    intro z n
    obtain ⟨_,u,_,f,rfl⟩ := mem_prod.mp n
    exact pair_mem_prod.mpr ⟨T.view.graph.1 u,T.view.graph.1 f⟩
  refine ⟨w,?_,?_,k false,k true,?_⟩
  · exact B.rel dm w.1 (by simp only [EdgeChoice,PartsG,Bool.false_eq_true,ite_false]; internal_def)
  · exact B.rel dm w.1 (by simp only [EdgeChoice,PartsG,ite_true]; internal_def)
  intro p i z _ l n
  obtain ⟨T,rfl⟩ := h _ i
  exact ((edge_choice_iff B T (t := false)).mp (rel_mem.mp l).2.2).2
    ((edge_choice_iff B T (t := true)).mp (rel_mem.mp n).2.2).2

end IU1634.Internal
