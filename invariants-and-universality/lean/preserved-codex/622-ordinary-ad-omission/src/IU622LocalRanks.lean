import IU622Cardinal
import IU311InternalUnite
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

/-- A stage computes the ranks only on the strict initial segment of x.
The graph elsewhere is immaterial. -/
def RangeBelow (M : Model.{u}) (W F x a : M.obj) :=
  ∀ z, M.mem z a ↔ ∃ y, M.atPair W y x ∧ z = read M F y

def Stage (M : Model.{u}) (W F x : M.obj) :=
  ∀ y, M.atPair W y x → RangeBelow M W F y (read M F y)

def Ranked (M : Model.{u}) (W x a : M.obj) :=
  ∃ F, Stage M W F x ∧ RangeBelow M W F x a

def rank (M : Model.{u}) (W x : M.obj) := pick M.empty (Ranked M W x)

theorem vRank (W : M.obj) (hf : V A f) : V A (fun t => rank M W (f t)) := by
  unfold rank
  apply V.pick (r:=fun t a => Ranked M W (f t) a) (V.const _)
  unfold Ranked Stage RangeBelow Sets.atPair
  obj311

variable {W I : M.obj}

theorem endpoints (h : IU622.WellOrders (native M) W I) {x y : M.obj}
    (e : M.atPair W x y) : M.mem x I ∧ M.mem y I := by
  obtain ⟨a,b,ha,hb,q⟩ := h.1 _ e
  obtain ⟨rfl,rfl⟩ := op_inj q
  exact ⟨ha,hb⟩

theorem min_bad (h : IU622.WellOrders (native M) W I) {P : M.obj → Prop}
    (d : D (base M) P) (ex : ∃ x, M.mem x I ∧ P x) :
    ∃ x, M.mem x I ∧ P x ∧ ∀ y, M.atPair W y x → ¬ P y := by
  obtain ⟨T,e⟩ := sep I d
  obtain ⟨a,ha,p⟩ := ex
  obtain ⟨x,hx,first⟩ := h.2.2.2.2 T (fun _ h' => ((e _).mp h').1)
    ⟨a,(e a).mpr ⟨ha,p⟩⟩
  exact ⟨x,((e x).mp hx).1,((e x).mp hx).2,
    fun y hy py => first _ ((e y).mpr ⟨(endpoints h hy).1,py⟩) hy⟩

theorem range_eq {F G x a b : M.obj} (f : RangeBelow M W F x a)
    (g : RangeBelow M W G x b)
    (s : ∀ y, M.atPair W y x → read M F y = read M G y) : a = b := by
  apply M.ext
  intro z
  rw [f,g]
  exact ⟨fun ⟨y,hy,e⟩ => ⟨y,hy,e.trans (s y hy)⟩,
         fun ⟨y,hy,e⟩ => ⟨y,hy,e.trans (s y hy).symm⟩⟩

theorem rank_unique (h : IU622.WellOrders (native M) W I) {x a b : M.obj}
    (u : Ranked M W x a) (v : Ranked M W x b) : a = b := by
  obtain ⟨F,f,r⟩ := u
  obtain ⟨G,g,s⟩ := v
  apply range_eq r s
  intro y hy
  apply Classical.byContradiction
  intro e
  obtain ⟨t,_,⟨ht,ne⟩,first⟩ := min_bad h
    (P:=fun t => M.atPair W t x ∧ read M F t ≠ read M G t)
    (by unfold Sets.atPair; obj311) ⟨y,(endpoints h hy).1,hy,e⟩
  apply ne
  apply range_eq (f t ht) (g t ht)
  exact fun z hz => Classical.byContradiction fun k =>
    first z hz ⟨h.2.2.2.1 _ _ _ hz ht,k⟩

theorem stage_rank (h : IU622.WellOrders (native M) W I) {x F : M.obj}
    (f : Stage M W F x) {y : M.obj} (e : M.atPair W y x) :
    rank M W y = read M F y := by
  have c : Ranked M W y (read M F y) :=
    ⟨F,fun z hz => f z (h.2.2.2.1 _ _ _ hz e),f y e⟩
  exact pick_spec c (fun _ k => rank_unique h k c)

theorem exists_rank (h : IU622.WellOrders (native M) W I) {x : M.obj} (hx : M.mem x I) :
    ∃ a, Ranked M W x a := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨t,_,bad,first⟩ := min_bad h (P:=fun y => ¬∃ a, Ranked M W y a)
    (by unfold Ranked Stage RangeBelow Sets.atPair; obj311) ⟨x,hx,ne⟩
  obtain ⟨F,_,e⟩ := map_exists I (f:=rank M W) (vRank W (V.root M))
  have stage : Stage M W F t := by
    intro y hy
    obtain ⟨a,c⟩ := Classical.byContradiction (first y hy)
    have eq : read M F y = a := (e y (endpoints h hy).1).trans
      (pick_spec c (fun _ k => rank_unique h k c))
    obtain ⟨G,g,r⟩ := c
    rw [eq]
    intro z
    rw [r]
    have same (s) (hs : M.atPair W s y) : read M F s = read M G s :=
      (e _ (endpoints h hs).1).trans (stage_rank h g hs)
    exact ⟨fun ⟨s,hs,u⟩ => ⟨s,hs,u.trans (same s hs).symm⟩,
      fun ⟨s,hs,u⟩ => ⟨s,hs,u.trans (same s hs)⟩⟩
  obtain ⟨J,j⟩ := sep I (p:=fun y => M.atPair W y t) (by unfold Sets.atPair; obj311)
  obtain ⟨a,r⟩ := IU823FO.replace J (f:=read M F) (by obj311)
  refine bad ⟨a,F,stage,?_⟩
  intro z
  rw [r]
  exact ⟨fun ⟨y,hy,p⟩ => ⟨y,((j _).mp hy).2,p⟩,
    fun ⟨y,hy,p⟩ => ⟨y,(j _).mpr ⟨(endpoints h hy).1,hy⟩,p⟩⟩

end IU622Join
