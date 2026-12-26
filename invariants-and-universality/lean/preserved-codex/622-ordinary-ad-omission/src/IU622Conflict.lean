import IU622OrdinalOmission
open IU16410 IU823FO Classical IU622F
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622Join
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

open IU311Internal
variable {mode : IU622.Mode}

def pairBound (M : Model.{u}) (C : M.obj) :=
  IU622.box (native M) (M.power (IU622.box (native M) (1 : N M).v C)) C

/-- Additional binary test used only while selecting the two omitted-family
copies. Its input is a singleton tuple, its last coordinate is a real. -/
def conflict (L : IU622.Data (native M) mode) (i : M.obj) :=
  IU311Internal.cut M (pairBound M L.C) (fun t =>
    ∃ x y, t = M.ordered x y ∧ M.mem y L.C ∧
      M.atPair (read M L.E i) (read M x M.empty) y)

theorem conflict_v (L : IU622.Data (native M) mode) : V (base M) (conflict L) := by
  unfold conflict
  apply vCut (V.const _)
  unfold Sets.atPair
  fo

theorem mem_conflict (L : IU622.Data (native M) mode) (i : M.obj) {x : M.obj}
    (hx : (native M).Map x (1 : N M).v L.C) (y : M.obj) :
    M.atPair (conflict L i) x y ↔ M.mem y L.C ∧
      M.atPair (read M L.E i) (read M x M.empty) y := by
  unfold conflict
  change M.mem (M.ordered x y) _ ↔ _
  rw [mem_cut _ (by unfold Sets.atPair; fo)]
  constructor
  · rintro ⟨_,a,b,e,u⟩
    obtain ⟨rfl,rfl⟩ := op_inj e
    exact u
  · intro h
    exact ⟨IU622.box_mem (zf M) (IU622.map_bound (zf M) hx (fun _ k => k)) h.1,x,y,rfl,h⟩

theorem row_meager (ad : AD M) (L : IU622.Data (native M) mode) {i : M.obj}
    (hi : M.mem i L.κ) : SmallSet M L.C 1 (conflict L i) := by
  obtain ⟨G,g⟩ := IU823FO.replace (conflict L i) (f:=M.ordered M.empty) (by fo)
  have e (x y : M.obj) : fiber M G M.empty x y ↔ M.atPair (conflict L i) x y := by
    unfold fiber Sets.atPair
    rw [g]
    constructor
    · rintro ⟨z,hz,u⟩
      exact (op_inj u).2.symm ▸ hz
    · exact fun t => ⟨_,t,rfl⟩
  apply small_congr (fun x y => (e x y).mpr)
  apply countable_KU ad L.cantor 1 G M.empty
  intro x hx
  obtain ⟨B,b⟩ := sep L.C (p:=fun y => M.atPair (read M L.E i) (read M x M.empty) y)
    (by unfold Sets.atPair; fo)
  have c : IU622.ClassOf (native M) L.E L.C i (read M x M.empty) B :=
    ⟨_,(L.relations.2 _ hi).2,b⟩
  exact ⟨B,L.small _ _ _ hi (hx.2 _ (next (0 : N M))).1 c,
    fun y => (b y).trans ((mem_conflict L i hx y).symm.trans (e x y).symm)⟩

theorem all_conflicts (ad : AD M) (L : IU622.Data (native M) mode) :
    IU622F.Small M L.C 1 (fun x y => ∃ i, M.mem i L.κ ∧
      M.atPair (read M L.E i) (read M x M.empty) y) := by
  obtain ⟨W,w,_⟩ := IU622.ordinal_order (zf M) L.rows
  obtain ⟨F,on,q⟩ := map_exists L.κ (conflict_v L)
  obtain ⟨R,r⟩ := IU823FO.replace L.κ (conflict_v L)
  have map : (native M).Map F L.κ (M.power (pairBound M L.C)) := by
    refine ⟨fun t ht => (on _).mp ht,?_⟩
    intro i hi
    refine ⟨?_,(on _).mpr ⟨i,hi,rfl⟩⟩
    change M.mem (read M F i) _
    rw [q i hi]
    apply (M.power_spec _ _).mpr
    intro z hz
    unfold conflict at hz
    rw [mem_cut _ (by unfold Sets.atPair; fo)] at hz
    exact hz.1
  have ran (s) : M.mem s R ↔ ∃ t, M.mem t L.κ ∧ read M F t = s := by
    rw [r]
    exact ⟨fun ⟨i,hi,e⟩ => ⟨i,hi,(q i hi).trans e.symm⟩,
      fun ⟨i,hi,e⟩ => ⟨i,hi,e.symm.trans (q i hi)⟩⟩
  have a := ordered_unions ad L.cantor 1 _ _ _ _ _ w map ran
    (fun i hi => by rw [q i hi]; exact row_meager ad L hi)
  obtain ⟨v,d,h⟩ := a
  refine ⟨v,d,?_⟩
  rintro x y hx hy ⟨i,hi,e⟩
  exact h _ _ hx hy ((M.union_spec _ _).mpr
    ⟨conflict L i,(r _).mpr ⟨i,hi,rfl⟩,(mem_conflict L i hx y).mpr ⟨hy,e⟩⟩)

end IU622Join
