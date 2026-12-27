import IU222ZeroOne

/-! Exact finite conditional counts for the original internal fair tape.
They are not a conditional expectation for arbitrary Borel observations. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU222FO.DigitPredictor
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 6100

/-- A literal observed prefix of the actual Borel graph used by the
    localization theorem. No numerical observation is substituted. -/
def Observed (G : M.obj) (o : Real M) (m : N M) (z : Real M) :=
  ∃ y : Real M, IU821FO.Rel G z y ∧ Agree y o m

def Cell (G : M.obj) (o x : Real M) (m n : N M) (z : Real M) :=
  Observed G o m z ∧ Agree z x n

def DigitCell (G : M.obj) (o x : Real M) (m n b : N M) (z : Real M) :=
  Cell G o x m n z ∧ bit z n = b

theorem observedD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o z : Γ → Real M} {m : Γ → N M} (g : V C G) (a : RV C o)
    (l : Num C m) (t : RV C z) : D C (fun x => Observed (G x) (o x) (m x) (z x)) := by
  unfold Observed
  apply D.exR
  let y := RV.view (V.last C)
  exact (relD g.up t.up y).and (agreeD y a.up l.up)

theorem cellD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o x z : Γ → Real M} {m n : Γ → N M} (g : V C G) (a : RV C o)
    (x₀ : RV C x) (l : Num C m) (k : Num C n) (t : RV C z) :
    D C (fun y => Cell (G y) (o y) (x y) (m y) (n y) (z y)) :=
  (observedD g a l t).and (agreeD t x₀ k)

theorem digitCellD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o x z : Γ → Real M} {m n b : Γ → N M} (g : V C G) (a : RV C o)
    (x₀ : RV C x) (l : Num C m) (k : Num C n) (j : Num C b) (t : RV C z) :
    D C (fun y => DigitCell (G y) (o y) (x y) (m y) (n y) (b y) (z y)) :=
  (cellD g a x₀ l k t).and ((bitD t k).eq j)

def mass (G : M.obj) (o x : Real M) (m n L : N M) :=
  size (Cell G o x m n) L
def digitMass (G : M.obj) (o x : Real M) (m n L b : N M) :=
  size (DigitCell G o x m n b) L

theorem massD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o x : Γ → Real M} {m n L : Γ → N M} (g : V C G) (a : RV C o)
    (x₀ : RV C x) (l : Num C m) (k : Num C n) (w : Num C L) :
    Num C (fun y => mass (G y) (o y) (x y) (m y) (n y) (L y)) := by
  unfold mass size
  apply countD
  unfold Family slice
  let j := Num.norm (V.last C)
  apply D.exR
  let z := RV.view (V.last C.up)
  exact (j.up.eq (cylD z w.up.up)).and (cellD g.up.up a.up.up x₀.up.up l.up.up k.up.up z)

theorem digitMassD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o x : Γ → Real M} {m n L b : Γ → N M} (g : V C G) (a : RV C o)
    (x₀ : RV C x) (l : Num C m) (k : Num C n) (w : Num C L) (v : Num C b) :
    Num C (fun y => digitMass (G y) (o y) (x y) (m y) (n y) (L y) (b y)) := by
  unfold digitMass size
  apply countD
  unfold Family slice
  let j := Num.norm (V.last C)
  apply D.exR
  let z := RV.view (V.last C.up)
  exact (j.up.eq (cylD z w.up.up)).and
    (digitCellD g.up.up a.up.up x₀.up.up l.up.up k.up.up v.up.up z)

theorem cell_local {G : M.obj} {o x : Real M} {m n L : N M}
    (h : Local L (Observed G o m)) (hn : n ≤ L) : Local L (Cell G o x m n) := by
  intro a b eq p
  exact ⟨h _ _ eq p.1,fun j hj => (eq j (tll hj hn)).symm.trans (p.2 j hj)⟩

theorem digit_local {G : M.obj} {o x : Real M} {m n L b : N M}
    (h : Local L (Observed G o m)) (hn : n < L) :
    Local L (DigitCell G o x m n b) := by
  intro a c e t
  exact ⟨cell_local h (le_of_lt hn) _ _ e t.1,(e _ hn).symm.trans t.2⟩

/-- At any true finite-local horizon the conditional row consists of
    the two real child counts over their exact parent count. -/
theorem mass_split {G : M.obj} {o x : Real M} {m n L : N M}
    (h : Local L (Observed G o m)) (hn : n < L) :
    mass G o x m n L = plus (digitMass G o x m n L 0) (digitMass G o x m n L 1) := by
  apply size_add (fun y => digitCellD (V.const G) (RV.const o) (RV.const x)
    (Num.const m) (Num.const n) (Num.const 0) y)
    (fun y => digitCellD (V.const G) (RV.const o) (RV.const x)
    (Num.const m) (Num.const n) (Num.const 1) y) (digit_local h hn)
  · intro _ a b
    exact nz (b.2.symm.trans a.2)
  · intro z
    constructor
    · intro p
      by_cases h : M.mem n.v z.v
      · exact .inr ⟨p,by simp [bit,h]⟩
      · exact .inl ⟨p,by simp [bit,h]⟩
    · exact fun a => a.elim And.left And.left

theorem advancing_digit (G : M.obj) (o x : Real M) (m n L : N M) :
    digitMass G o x m n L (bit x n) = mass G o x m (S n) L := by
  unfold digitMass mass
  congr 1
  funext y
  apply propext
  constructor
  · intro h
    refine ⟨h.1.1,fun i hi => ?_⟩
    rcases ltS.mp hi with rfl|e
    · exact h.2
    exact h.1.2 i e
  · intro h
    exact ⟨⟨h.1,h.2.mono (.inr (next n))⟩,h.2 n (next n)⟩

theorem mass_positive {G : M.obj} {o x : Real M} {m n L : N M}
    (h : Observed G o m x) : 0 < mass G o x m n L := by
  have p : Region M (Cell G o x m n) := fun y =>
    cellD (V.const G) (RV.const o) (RV.const x) (Num.const m) (Num.const n) y
  have c : Card (fun w : N M => w = Cyl x L) 1 := Card.one (fun _ => Iff.rfl)
  have u := c.subset (size_card p L) (fun w e => ⟨x,e,h,fun _ _ => rfl⟩)
  exact Sle.mp u

/-- Internally coded dyadic denominators are stable across larger
    genuinely local horizons; counts for the parent and child are
    both multiplied by the same exact power of two. -/
theorem common_rescale {G : M.obj} {o x : Real M} {m n L : N M}
    (h : Local L (Observed G o m)) (hn : n < L) (k b : N M) :
    mass G o x m n (plus L k) = stretch (mass G o x m n L) k ∧
    digitMass G o x m n (plus L k) b = stretch (digitMass G o x m n L b) k :=
  ⟨size_scale (fun y => cellD (V.const G) (RV.const o) (RV.const x)
      (Num.const m) (Num.const n) y) (cell_local h (le_of_lt hn)) k,
    size_scale (fun y => digitCellD (V.const G) (RV.const o) (RV.const x)
      (Num.const m) (Num.const n) (Num.const b) y) (digit_local h hn) k⟩

def chooseBit (G : M.obj) (o x : Real M) (m n L : N M) : N M :=
  if digitMass G o x m n L 0 ≤ digitMass G o x m n L 1 then 1 else 0

theorem chooseBitD {Γ : Type u} {C : Ctx M Γ} {G : Γ → M.obj}
    {o x : Γ → Real M} {m n L : Γ → N M} (g : V C G) (a : RV C o)
    (x₀ : RV C x) (l : Num C m) (k : Num C n) (w : Num C L) :
    Num C (fun y => chooseBit (G y) (o y) (x y) (m y) (n y) (L y)) :=
  Num.cond ((digitMassD g a x₀ l k w (Num.const 0)).le (digitMassD g a x₀ l k w (Num.const 1)))
    (Num.const 1) (Num.const 0)

theorem majority_at_local_horizon {G : M.obj} {o x : Real M} {m n L : N M}
    (h : Local L (Observed G o m)) (hn : n < L) :
    let j := chooseBit G o x m n L
    mass G o x m n L ≤ plus (digitMass G o x m n L j) (digitMass G o x m n L j) := by
  rw [mass_split h hn]
  unfold chooseBit
  split
  · exact monoL _ ‹_ ≤ _›
  · rw [comm]
    exact monoL _ (Or.inr ((total _ _).resolve_left ‹¬_›))

/-- One internally coded table provides every finite query at once,
    without making any locality claim for a general Borel graph.
    Indices are (observation length, (input depth, horizon)). -/
theorem predictor_table (G : M.obj) (o x : Real M) :
    ∃ f : M.obj, ∀ m n L : N M, val M f (cp m (cp n L)) = chooseBit G o x m n L := by
  let i := Num.norm (V.root M)
  obtain ⟨f,e⟩ := graph_exists (t := fun i =>
      chooseBit G o x (lo i) (lo (hi i)) (hi (hi i)))
    (chooseBitD (V.const G) (RV.const o) (RV.const x) i.lo i.hi.lo i.hi.hi)
  refine ⟨f,fun m n L => ?_⟩
  rw [e.fun_eq]
  simp

end IU222FO.DigitPredictor
