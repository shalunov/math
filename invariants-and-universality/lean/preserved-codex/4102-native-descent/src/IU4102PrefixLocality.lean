import IU4102RawPlacement
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem rawStepLocal {w C a L W A G K M P D D' i R f : V}
    (data : ∀ U, val D i U ↔ val D' i U) :
    AddressStep w C a L W A G K M P D i R f ↔ AddressStep w C a L W A G K M P D' i R f := by
  have succ {j : V} :
      RawSuccessorAt w C A G K M P D i j R f ↔ RawSuccessorAt w C A G K M P D' i j R f := by
    simp only [RawSuccessorAt,data]
  simp only [AddressStep,data,succ]

def EvalMismatch (J J' i : V) : Prop :=
  ∃ f g, val J i f ∧ val J' i g ∧ f ≠ g

def evalMismatchF (J J' i : Nat) : F :=
  ex (ex (both (valF (J+2) (i+2) 1) (both (valF (J'+2) (i+2) 0) (.imp (.eq 1 0) .bot))))

theorem evalMismatchS (s : Nat → V) (J J' i : Nat) :
    sat (evalMismatchF J J' i) s ↔ EvalMismatch (s J) (s J') (s i) := by
  simp only [evalMismatchF,EvalMismatch,exS,andS,valS,sat,push,Ne,Not]

/-- Literal same raw prefix implies literal same evaluated histories.
The two completions may differ arbitrarily beyond the anchor. All
typing and unique-step checks are on the same fixed native address
banks. -/
theorem actualRawPrefixLocality (H : ZF V)
    {w a L C E Q W P A G K M D D' J J' u : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (lay : RawAddressLayout w a L W P) (raw : RawAddressData w a D)
    (ua : le u a)
    (hA : fam A (fun i => le i a)) (tA : ∀ i x, val A i x → row C i x)
    (hG : fam G (fun i => le i a)) (hK : fam K (fun i => le i a))
    (tag : ∀ i g h, val G i g → val K i h → BinaryRankTags C E i g h)
    (hM : fam M (LiftRecord C a))
    (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (left : RawEvaluation w C a L W A G K M P D J)
    (right : RawEvaluation w C a L W A G K M P D' J')
    (same : ∀ i, i ∈ u → ∀ U, val D i U ↔ val D' i U) :
    ∀ i, i ∈ u → ∀ f, val J i f ↔ val J' i f := by
  obtain ⟨Bad,eBad⟩ := sep H u (EvalMismatch J J') (evalMismatchF 1 2 0)
    (push J fun _ => J') (by intros; simp only [evalMismatchS,push])
  have vu : ord u := leOrd ha ua
  have no : void Bad := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,ib,min'⟩ := H.2.1 Bad h
    obtain ⟨iu,f,g,if',ig,e⟩ := (eBad i).mp ib
    have ia := subOfLe ha ua i iu
    obtain ⟨R,r,_,sf⟩ := left.2 i f ia if'
    obtain ⟨S,s,_,sg⟩ := right.2 i g ia ig
    have dom : (fun k : V => k ∈ i ∧ el a k) = el i :=
      funext fun k => propext (and_iff_left_of_imp fun ki => ha.1 i ia k ki)
    have ri : fam R (el i) := dom ▸ familyPast left.1 r
    have si : fam S (el i) := dom ▸ familyPast right.1 s
    have pastSame : R = S := by
      refine graphValUnique H ri si fun k y => ⟨?_,?_⟩
      · intro ky
        obtain ⟨ki,v⟩ := (valPast r).mp ky
        obtain ⟨z,kz⟩ := total si ki
        have same' : y = z := Classical.byContradiction fun bad =>
          min' k ki ((eBad k).mpr ⟨vu.1 i iu k ki,y,z,v,((valPast s).mp kz).2,bad⟩)
        exact same'.symm ▸ kz
      · intro ky
        obtain ⟨ki,v⟩ := (valPast s).mp ky
        obtain ⟨z,kz⟩ := total ri ki
        have same' : z = y := Classical.byContradiction fun bad =>
          min' k ki ((eBad k).mpr ⟨vu.1 i iu k ki,z,y,((valPast r).mp kz).2,v,bad⟩)
        exact same' ▸ kz
    subst S
    have good (k y : V) (ky : val R k y) : RankedRoster w C k y :=
      (left.2 k y (ha.1 i ia k (typed ri ky).1) ((valPast r).mp ky).2).choose_spec.2.1
    obtain ⟨y,_,ey⟩ := addressStepTotal H hw ha lad tw lay raw hA tA hG hK tag hM eM i R (.inl ia) ri good
    exact e (((ey f).mp sf).trans ((ey g).mp ((rawStepLocal (same i iu)).mpr sg)).symm)
  intro i iu f
  refine ⟨?_,?_⟩
  · intro v
    obtain ⟨g,g'⟩ := total right.1 (subOfLe ha ua i iu)
    have e : f = g := Classical.byContradiction fun eq =>
      no i ((eBad i).mpr ⟨iu,f,g,v,g',eq⟩)
    exact e.symm ▸ g'
  · intro v
    obtain ⟨g,g'⟩ := total left.1 (subOfLe ha ua i iu)
    have e : g = f := Classical.byContradiction fun eq =>
      no i ((eBad i).mpr ⟨iu,g,f,g',v,eq⟩)
    exact e ▸ g'

end IU4102.Native
