import IU4101ParentedSuccessorReadout

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101ChartLift
open IU4101ThirdPrefixNames IU4101SemanticSuccessor IU4101RootedSuccessorReadout IU4101EarlySemanticChain
open IU4101ParentedSuccessorReadout IU4101FirstAddressRanks IU4102.Native Classical
noncomputable section
namespace IU4101ParentedValueBank
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 26000000
set_option maxRecDepth 11000
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem parent_coord_code {Z r : M.obj} {k n : Γ → N M} (dk : Num A k) (dn : Num A n) :
    IU823FO.D A (fun s => ParentCoord Z (k s).v r (n s).v) := by
  apply ((dk.v.ord ((V.const r).ord dn.v)).mem (V.const Z)).congr
  intro s
  constructor
  · intro h
    exact ⟨_,(val_iff _ _ _).mpr h,(pair_iff _ _ _).mpr rfl⟩
  · rintro ⟨o,h,q⟩
    exact ((pair_iff _ _ _).mp q) ▸ (val_iff _ _ _).mp h

def ParentPick (b : ValueBank M) (Z r D : M.obj) (k : N M) (y : M.obj) :=
  ∃ n : N M, ParentCoord Z k.v r n.v ∧ y = b.value D n

theorem parent_pick_code (b : ValueBank M) (Z r : M.obj)
    {x y : Γ → M.obj} {k : Γ → N M} (dx : V A x) (dk : Num A k) (dy : V A y) :
    IU823FO.D A (fun s => ParentPick b Z r (x s) (k s) (y s)) := by
  apply IU823FO.D.exN
  let n := Num.norm (V.last A)
  exact (parent_coord_code (Z:=Z) (r:=r) dk.up n).and (dy.up.eq (b.internal dx.up n))

/-- The actual model set is empty at a root and an actual singleton at a
    child, even if the earlier parent value itself is the empty set. -/
def parentSet (b : ValueBank M) (Z r D : M.obj) (k : N M) :=
  IU311Internal.cut M b.cap (ParentPick b Z r D k)

theorem parent_set_code (b : ValueBank M) (Z r : M.obj) {x : Γ → M.obj} {k : Γ → N M}
    (dx : V A x) (dk : Num A k) : V A (fun s => parentSet b Z r (x s) (k s)) :=
  IU311Internal.vCut (V.const b.cap) (parent_pick_code b Z r dx.up dk.up (V.last A))

theorem parent_set_mem (b : ValueBank M) (Z r D : M.obj) (k : N M) (y : M.obj) :
    M.mem y (parentSet b Z r D k) ↔ ParentPick b Z r D k y := by
  unfold parentSet
  rw [IU311Internal.mem_cut _ (parent_pick_code b Z r (V.const D) (Num.const k) (V.root M))]
  constructor
  · exact And.right
  · rintro ⟨n,h,rfl⟩
    exact ⟨b.bounded D n,n,h,rfl⟩

theorem parent_set_option {Z i r D : M.obj} (pl : ParentPlan M.omega i Z)
    (b : ValueBank M) (k : N M) (y : M.obj) :
    M.mem y (parentSet b Z r D k) ↔ parentValue b Z r D k = some y := by
  rw [parent_set_mem]
  constructor
  · rintro ⟨n,h,rfl⟩
    simp only [parentValue,(parentIndex_some pl).mpr h,Option.map_some]
  · intro h
    cases e : parentIndex Z r k.v with
    | none => simp [parentValue,e] at h
    | some n =>
      have eq : b.value D n = y := by simpa only [parentValue,e,Option.map_some,Option.some.injEq] using h
      exact ⟨n,(parentIndex_some pl).mp e,eq.symm⟩

theorem option_ext (x y : Option M.obj) (h : ∀ z, x = some z ↔ y = some z) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some z => cases (h z).mpr rfl
  | some z => exact ((h z).mp rfl).symm

theorem parent_set_eq {Z i r D U : M.obj} (pl : ParentPlan M.omega i Z)
    (b : ValueBank M) (k l : N M) :
    parentSet b Z r D k = parentSet b Z r U l ↔ parentValue b Z r D k = parentValue b Z r U l := by
  constructor
  · intro e
    apply option_ext
    intro y
    exact (parent_set_option pl b k y).symm.trans ((show _ ↔ M.mem y (parentSet b Z r U l) from e ▸ Iff.rfl).trans
      (parent_set_option pl b l y))
  · intro e
    apply M.ext
    intro y
    exact (parent_set_option pl b k y).trans ((show _ ↔ parentValue b Z r U l = some y from e ▸ Iff.rfl).trans
      (parent_set_option pl b l y).symm)

def jointCap (C E : M.obj) := M.power (M.power (M.sUnion (M.pair C E)))

theorem joint_bounded {C E x y : M.obj} (hx : M.mem x C) (hy : M.mem y E) :
    M.mem (M.ordered x y) (jointCap C E) := by
  apply (M.power_spec _ _).mpr
  intro p pm
  have xU := (M.union_spec (M.pair C E) x).mpr ⟨C,(M.pair_spec C E C).mpr (.inl rfl),hx⟩
  have yU := (M.union_spec (M.pair C E) y).mpr ⟨E,(M.pair_spec C E E).mpr (.inr rfl),hy⟩
  apply (M.power_spec _ _).mpr
  intro a ha
  change M.mem p (M.pair (M.pair x x) (M.pair x y)) at pm
  rcases (M.pair_spec _ _ _).mp pm with e|e
  · rcases (M.pair_spec _ _ _).mp (e ▸ ha) with h|h <;> exact h.symm ▸ xU
  · rcases (M.pair_spec _ _ _).mp (e ▸ ha) with h|h
    · exact h.symm ▸ xU
    · exact h.symm ▸ yU

theorem ordered_eq {x y z t : M.obj} : M.ordered x y = M.ordered z t ↔ x = z ∧ y = t := by
  exact ⟨fun e => IU4103.pairInj ((pair_iff _ _ _).mpr rfl) ((pair_iff _ _ _).mpr e),fun ⟨a,b⟩ => a ▸ b ▸ rfl⟩

/-- Both interpreted components are actual internally bounded values in
    the same model and can be read by one coded formula. -/
def addressed (b c : ValueBank M) (Z r j : M.obj) : ValueBank M where
  cap := jointCap (successor b j).cap (M.power c.cap)
  value := fun x k => M.ordered ((successor b j).value x k) (parentSet c Z r x k)
  bounded := fun x k => joint_bounded ((successor b j).bounded x k) ((M.power_spec _ _).mpr
    (fun y h => by obtain ⟨n,_,rfl⟩ := (parent_set_mem c Z r x k y).mp h; exact c.bounded x n))
  internal := fun dx dk => ((successor b j).internal dx dk).ord (parent_set_code c Z r dx dk)

theorem addressed_equality {Z i r j D U : M.obj} (pl : ParentPlan M.omega i Z)
    (b c : ValueBank M) (k l : N M) :
    (addressed b c Z r j).value D k = (addressed b c Z r j).value U l ↔
      (successor b j).value D k = (successor b j).value U l ∧
      parentValue c Z r D k = parentValue c Z r U l :=
  ordered_eq.trans (and_congr Iff.rfl (parent_set_eq pl c k l))

/-- The first possible genuine parent is read at rank 3 from the same
    rank 6 hardware. Both the rank 3 and rank 5 input banks are supplied
    by the predecessor theorem, not assumed or replaced. -/
theorem actual_sixth_compare {P : RawPlan M}
    {L C E Q W T A G K M' B F' S Y p z i j r s t u : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K M' P.X B F' S Y p P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (ra : M.mem r P.a) (sa : M.mem s P.a) (ta : M.mem t P.a) (ua : M.mem u P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (sr : IU4102.succ j r) (ss : IU4102.succ r s) (st : IU4102.succ s t) (su : IU4102.succ t u) :
    let b₃ := successor (initialTwo z i j) r
    let b₄ := successor b₃ s
    let b₅ := successor b₄ t
    ∃ Z, IU4102.val T u Z ∧ Compare (addressed b₅ b₃ Z r u) B E u := by
  dsimp only
  obtain ⟨c₃,_,c₅⟩ := first_five_semantic_compare diagram scheduled tw lad ha
    za ia ja ra sa ta zv si sj sr ss st
  let hw := diagram.toFixedBank.toFixedHardware
  obtain ⟨Z,e⟩ := IU4103.total hw.layout.parents ⟨ua,t,su⟩
  have pr (k a n : M.obj) (h : ParentCoord Z k a n) :=
    sixth_parent_rank P diagram lad scheduled zv si sj sr ss st su e h
  have ru := (su r).mpr (.inl ((st r).mpr (.inl ((ss r).mpr (.inr rfl)))))
  refine ⟨Z,e,fun v u vf ut k l => ?_⟩
  exact (compare_with_parent diagram tw lad ha ta ua su ru e pr _ _ c₅ c₃
    v u vf ut k l).trans (addressed_equality (hw.layout.plan _ _ _ e su) _ _ k l).symm

end IU4101ParentedValueBank
