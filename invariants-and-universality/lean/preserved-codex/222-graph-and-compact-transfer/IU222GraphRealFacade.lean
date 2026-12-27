import IU823Real

/-! A same-carrier presentation of the actual membership model. Only the
application notation is changed; the pure membership language is unchanged. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU222FO.GraphRealFacade
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 6100

/-- Use the genuine unique read of an internal ordered-pair graph for app. -/
def withRead (M : Model.{u}) : Sets.{u} :=
  { M.toSets with app := read M }

theorem withRead_application (M : Model.{u}) {f x y : M.obj}
    (h : (withRead M).atPair f x y)
    (u : ∀ z, (withRead M).atPair f x z → z = y) :
    (withRead M).app f x = y := by
  exact pick_spec (p:=M.atPair f x) h u

theorem withRead_formula (M : Model.{u}) (p : Formula) (s : Nat → M.obj) :
    p.holds (withRead M).mem s ↔ p.holds M.mem s := Iff.rfl

private theorem succ_objects (M : Model.{u}) (a x : M.obj) :
    M.mem x (M.toSets.succ a) ↔ M.mem x a ∨ x = a := by
  change M.mem x (M.sUnion (M.pair a (M.pair a a))) ↔ _
  rw [M.union_spec]
  constructor
  · rintro ⟨y,hy,h⟩
    rcases (M.pair_spec _ _ _).mp hy with rfl|rfl
    · exact .inl h
    · exact .inr (((M.pair_spec _ _ _).mp h).elim id id)
  · intro w
    rcases w with h|e
    · exact ⟨a,(M.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · subst x
      exact ⟨M.pair a a,(M.pair_spec _ _ _).mpr (.inr rfl),
        (M.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem two_objects (M : Model.{u}) (x : M.obj) :
    M.mem x (withRead M).two ↔ x = (0 : N M).v ∨ x = (1 : N M).v := by
  change M.mem x (M.toSets.succ (1 : N M).v) ↔ _
  rw [succ_objects]
  change M.mem x (M.toSets.succ M.empty) ∨ x = (1 : N M).v ↔ _
  rw [succ_objects]
  exact or_congr ⟨fun t => t.elim (fun z => (M.empty_spec _ z).elim) id,Or.inr⟩ Iff.rfl

def BinaryGraph (M : Model.{u}) (g : M.obj) :=
  (withRead M).Map g (withRead M).omega (withRead M).two

theorem graph_read_raw {f : Fn M} {g : M.obj} (h : Graph f g) (i : N M) :
    read M g i.v = (f i).v := by
  change (withRead M).app g i.v = _
  apply withRead_application M ((h _).mpr ⟨i,rfl⟩)
  intro y hy
  obtain ⟨k,e⟩ := (h _).mp hy
  obtain ⟨a,b⟩ := op_inj (M:=M) e
  exact b.trans (congrArg (fun v => (f v).v) (N.ext a).symm)

theorem binaryGraph_of_graph {f : Fn M} {g : M.obj}
    (h : Graph f g) (bits : ∀ i, f i = 0 ∨ f i = 1) : BinaryGraph M g := by
  refine ⟨?_,?_⟩
  · intro t e
    obtain ⟨i,rfl⟩ := (h _).mp e
    exact ⟨i.v,i.ok,by rw [show (withRead M).app g i.v = _ from graph_read_raw h i]; rfl⟩
  · intro x hx
    let i : N M := ⟨x,hx⟩
    change M.mem (read M g i.v) (withRead M).two ∧ M.atPair g i.v (read M g i.v)
    rw [graph_read_raw h i]
    exact ⟨(two_objects _ _).mpr ((bits i).imp (congrArg N.v) (congrArg N.v)),
      (h _).mpr ⟨i,rfl⟩⟩

theorem binaryGraph_graph {g : M.obj} (h : BinaryGraph M g) :
    Graph (val M g) g ∧ ∀ i, val M g i = 0 ∨ val M g i = 1 := by
  have e (i : N M) : read M g i.v = (0 : N M).v ∨ read M g i.v = (1 : N M).v :=
    (two_objects _ _).mp (h.2 i.v i.ok).1
  have rv (i : N M) : (val M g i).v = read M g i.v := by
    rcases e i with a|b
    · rw [val,a,asN_v]
    · rw [val,b,asN_v]
  refine ⟨fun t => ⟨?_,?_⟩,fun i => ?_⟩
  · intro z
    obtain ⟨x,hx,a⟩ := h.1 t z
    let i : N M := ⟨x,hx⟩
    exact ⟨i,a.trans (congrArg (M.ordered x) (rv i).symm)⟩
  · rintro ⟨i,rfl⟩
    rw [rv i]
    exact (h.2 i.v i.ok).2
  · exact (e i).imp (fun a => N.ext ((rv i).trans a)) (fun b => N.ext ((rv i).trans b))

def characteristicGraph (r : Real M) : M.obj := graphOf (bit r)

def subsetReal (g : M.obj) : Real M := tape (val M g)

theorem characteristicGraph_graph (r : Real M) :
    Graph (bit r) (characteristicGraph r) := (bitIn r).graph

theorem characteristicGraph_binary (r : Real M) :
    BinaryGraph M (characteristicGraph r) := by
  apply binaryGraph_of_graph (characteristicGraph_graph r)
  intro i
  unfold bit
  split
  · exact .inr rfl
  · exact .inl rfl

theorem characteristicGraph_read (r : Real M) (i : N M) :
    (withRead M).app (characteristicGraph r) i.v = (bit r i).v :=
  graph_read_raw (characteristicGraph_graph r) i

theorem characteristicGraph_read_one (r : Real M) (i : N M) :
    (withRead M).app (characteristicGraph r) i.v = (1 : N M).v ↔ M.mem i.v r.v := by
  rw [characteristicGraph_read]
  change (bit r i).v = (1 : N M).v ↔ _
  have e : (bit r i).v = (1 : N M).v ↔ bit r i = 1 := ⟨N.ext,congrArg N.v⟩
  rw [e]
  unfold bit
  by_cases b : M.mem i.v r.v
  · simp [b]
  · rw [ite_eq_right b]
    exact iff_of_false (Ne.symm nz) b

theorem subset_characteristic_roundtrip (r : Real M) :
    subsetReal (M:=M) (characteristicGraph r) = r := by
  unfold subsetReal
  rw [(characteristicGraph_graph r).fun_eq]
  exact Real.by_bit fun i => ((bitIn r).bit_tape i).trans (bit_bool _ _)

theorem subsetReal_read {g : M.obj} (h : BinaryGraph M g) (i : N M) :
    bit (subsetReal g) i = val M g i := by
  obtain ⟨u,c⟩ := binaryGraph_graph h
  unfold subsetReal
  rw [(show Inside (val M g) from ⟨g,u⟩).bit_tape]
  rcases c i with t|t <;> rw [t] <;> simp

theorem characteristic_subset_roundtrip {g : M.obj} (h : BinaryGraph M g) :
    characteristicGraph (subsetReal g) = g := by
  have e : bit (subsetReal g) = val M g := funext (subsetReal_read h)
  apply (characteristicGraph_graph (subsetReal g)).eq
  rw [e]
  exact (binaryGraph_graph h).1

/-- A literal two-sided correspondence, with no choice of a second real
    code and no unrepresented graph points. -/
theorem binaryGraph_iff_characteristic (g : M.obj) :
    BinaryGraph M g ↔ ∃ r : Real M, characteristicGraph r = g ∧
      ∀ x : Real M, characteristicGraph x = g → x = r := by
  constructor
  · intro h
    refine ⟨subsetReal g,characteristic_subset_roundtrip h,fun r e => ?_⟩
    rw [← e,subset_characteristic_roundtrip]
  · rintro ⟨r,rfl,_⟩
    exact characteristicGraph_binary r

theorem characteristicGraphD {Γ : Type u} {A : Ctx M Γ} {r : Γ → Real M} (a : RV A r) :
    V A (fun x => characteristicGraph (r x)) := a.bit.graph

theorem subsetRealD {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj} (a : V A f) :
    RV A (fun x => subsetReal (f x)) := (FnV.rd a).tape

end IU222FO.GraphRealFacade
