import Stage922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open TypicalConstantSelection (FieldInvariant)

def field (e : ℕ) : Set (W × X) := {p | Holds e (prod p.1 p.2)}

def onCube (e : ℕ) (q : Q) (y : X) := ∀ x ∈ Ext q, (x,y) ∈ field e

def numeric (u : X) := fun i => (u i == 1).toNat

theorem numeric_flat (u : X) : numeric u = flat (array u) := by
  funext i
  simp [numeric,flat,array]

def numRead {v : ℕ → X → X} (h : Oracle v) :
    Oracle (fun i u => numeric (v i u)) := fun g =>
  ((h g).map₂ (Read.const 1) Primrec.beq).map (Primrec.dom_bool Bool.toNat)

def zipRead {v w : ℕ → X → X} (h : Oracle v) (g : Oracle w) :
    Oracle (fun i u => zip (v i u) (w i u)) := fun f => (h f).p (g f)

def checked (e : ℕ) (x z : X) (b : Bool) (g a i : ℕ) :=
  Check e (fun _ => x) z g a i ∧ val z 0 0 = b

def checkedTest {v w : ℕ → X → X}
    {n g a i : ℕ → X → ℕ} (hn : Read n) (hv : Oracle v) (hw : Oracle w)
    (b : Bool) (hg : Read g) (ha : Read a) (hi : Read i) :
    Test (fun k u => checked (n k u) (v k u) (w k u) b (g k u) (a k u) (i k u)) :=
  (check_test (I := fun k u _ => v k u) hn hw hg ha hi hv).and
    (Test.eq (hw.bit (Read.const 0) (Read.const 0)) (Read.const b))

theorem checked_iff (e : ℕ) (x z : X) (b : Bool) :
    (∀ g a i, checked e x z b g a i) ↔ Witness e x b z := by
  simp only [checked,Witness,Audit,forall_and,forall_const]

theorem positive {e : ℕ} (he : Valid e) (x : X) :
    Holds e x ↔ ∃ z, Witness e x true z := by
  simpa using polarities he x true

theorem negative {e : ℕ} (he : Valid e) (x : X) :
    ¬Holds e x ↔ ∃ z, Witness e x false z := by
  simpa using polarities he x false

def cubeFault (u : X) (g a i j : ℕ) :=
  let w := lane u 2
  let x := numeric (lane w 0)
  let v := lane u 1
  checked (number u) (zip x (right ∘ v)) (lane w 1) false g a i ∧
    (left (v j) = 0 ∨ left (v j) = x j + 1)

def cubeCheck : Test (ForFour cubeFault) := by
  have l : Oracle (fun _ u => lane u 1) := inputs.col 1
  have w : Oracle (fun _ u => lane u 2) := inputs.col 2
  have r : Oracle (fun _ u => right ∘ lane u 1) := fun h => (l h).r
  have x : Oracle (fun _ u => numeric (lane (lane u 2) 0)) := numRead (w.col 0)
  have j := Read.var.r.r
  exact (checkedTest number_read (zipRead x r) (w.col 1) false Read.var.l.l
    Read.var.l.r Read.var.r.l).and ((Test.eq (l j).l (Read.const 0)).or
      (Test.eq (l j).l ((x j).map Primrec.succ)))

theorem cubeCheck_pr : Primrec cubeCheck.check := cubeCheck.pr

theorem ext_tags (q : Q) (x : W) :
    (∀ j, tags q j = 0 ∨ tags q j = flat x j + 1) ↔ x ∈ Ext q := by
  have p (b : Option Bool) (v : Bool) :
      (tag b = 0 ∨ tag b = v.toNat + 1) ↔ (b = none ∨ b = some v) := by
    rcases b with _ | (_|_) <;> cases v <;> decide
  simp only [tags,flat,p]
  exact ⟨fun h i j => by simpa only [unpair_pair] using h (pair i j),
    fun h _ => h _ _⟩

theorem cube_run (e : ℕ) (q : Q) (y z : X) :
    (∀ m, cubeCheck.check (pref (tape e (zip (tags q) y) z) m) = true) ↔
    Witness e (prod (array (lane z 0)) y) false (lane z 1) ∧ array (lane z 0) ∈ Ext q := by
  refine (four cubeCheck (tape e (zip (tags q) y) z)).symm.trans ?_
  have eq : right ∘ zip (tags q) y = y := by funext i; simp [zip,right]
  simp only [cubeFault,number,tape,lane_join,numeric_flat,eq,forall_and,forall_const]
  simp only [zip,left,unpair_pair]
  exact and_congr (checked_iff _ _ _ _) (ext_tags _ _)

theorem cube_reject {e : ℕ} (he : Valid e) (q : Q) (y : X) :
    onCube e q y ↔ ∀ z, ∃ m, cubeCheck.check (pref (tape e (zip (tags q) y) z) m) = false := by
  apply not_iff_not.mp
  simp only [not_forall,not_exists,Bool.not_eq_false,cube_run,onCube,field,
    Set.mem_ofPred_eq,negative he]
  constructor
  · rintro ⟨x,hx,v,hv⟩
    refine ⟨InvariantsUniversality.Effective.KW922Eval.join
      (fun i => if i = 0 then flat x else v),?_⟩
    simpa only [lane_join,ite_true,one_ne_zero,ite_false,array_flat] using And.intro hv hx
  exact fun ⟨_,h,hx⟩ => ⟨_,hx,_,h⟩

def threshold (x y : W) (u : X) (r j : ℕ) :=
  u 0 ≤ r → u (r+1) ≤ j → x r j = y r j

theorem rows_iff (x y : W) : F x y ↔ ∃ u, ∀ r j, threshold x y u r j := by
  constructor
  · rintro ⟨R,h⟩
    have a (i : ℕ) : ∃ k, ∀ j, R ≤ i → k ≤ j → x i j = y i j := by
      by_cases g : R ≤ i
      · obtain ⟨k,hk⟩ := h i g
        exact ⟨k,fun j _ hj => hk j hj⟩
      exact ⟨0,fun _ e => (g e).elim⟩
    choose k hk using a
    exact ⟨fun n => Nat.casesOn (motive := fun _ => ℕ) n R k, hk⟩
  rintro ⟨u,h⟩
  exact ⟨u 0,fun i hi => ⟨u (i+1),fun j hj => h i j hi hj⟩⟩

def violation (u : X) (g a i _ : ℕ) :=
  let z := lane u 2
  checked (number u) (zip (numeric (lane z 0)) (lane z 2)) (lane z 3) true g a i ∧
  checked (number u) (zip (numeric (lane z 1)) (lane z 2)) (lane z 4) false g a i ∧
  threshold (array (lane z 0)) (array (lane z 1)) (lane z 5) g a

def invCheck : Test (ForFour violation) := by
  have z : Oracle (fun _ u => lane u 2) := inputs.col 2
  have r := Read.var.l.l
  have j := Read.var.l.r
  have k := Read.var.r.l
  have bit (t : ℕ) := (z.col t (r.p j)).map₂ (Read.const 1) Primrec.beq
  exact (checkedTest number_read (zipRead (numRead (z.col 0)) (z.col 2))
    (z.col 3) true r j k).and <|
    (checkedTest number_read (zipRead (numRead (z.col 1)) (z.col 2))
      (z.col 4) false r j k).and <|
    (Test.le (z.col 5 (Read.const 0)) r).imp <|
      (Test.le (z.col 5 (r.map Primrec.succ)) j).imp (Test.eq (bit 0) (bit 1))

theorem invCheck_pr : Primrec invCheck.check := invCheck.pr

theorem inv_run (e : ℕ) (z : X) :
    (∀ m, invCheck.check (pref (tape e id z) m) = true) ↔
    Witness e (prod (array (lane z 0)) (lane z 2)) true (lane z 3) ∧
    Witness e (prod (array (lane z 1)) (lane z 2)) false (lane z 4) ∧
    ∀ r j, threshold (array (lane z 0)) (array (lane z 1)) (lane z 5) r j := by
  refine (four invCheck (tape e id z)).symm.trans ?_
  simp only [violation,number,tape,lane_join,numeric_flat,forall_and,forall_const,checked_iff]
  rfl

theorem inv_reject {e : ℕ} (he : Valid e) :
    FieldInvariant TypicalConstantSelection.F (field e) ↔
      ∀ z, ∃ m, invCheck.check (pref (tape e id z) m) = false := by
  have d : FieldInvariant TypicalConstantSelection.F (field e) ↔
      ∀ x y, F x y → ∀ a, Holds e (prod x a) → Holds e (prod y a) := by
    constructor
    · intro h x y f a p
      change a ∈ Prod.mk y ⁻¹' field e
      rw [← h _ _ ((F_window _ _).mp f)]
      exact p
    intro h x y f
    have g := (F_window _ _).mpr f
    exact Set.ext fun a => ⟨h x y g a,h y x g.symm a⟩
  rw [d]
  constructor
  · intro h z
    by_contra! g
    obtain ⟨a,b,t⟩ := (inv_run e z).mp (by simpa using g)
    exact (negative he _).mpr ⟨_,b⟩ (h _ _ ((rows_iff _ _).mpr ⟨_,t⟩) _ ((positive he _).mpr ⟨_,a⟩))
  intro h x y f a hx
  by_contra hy
  obtain ⟨v,hv⟩ := (positive he _).mp hx
  obtain ⟨w,hw⟩ := (negative he _).mp hy
  obtain ⟨t,ht⟩ := (rows_iff _ _).mp f
  let s : ℕ → X
    | 0 => flat x
    | 1 => flat y
    | 2 => a
    | 3 => v
    | 4 => w
    | _ => t
  obtain ⟨m,hm⟩ := h (InvariantsUniversality.Effective.KW922Eval.join s)
  suffices ∀ j, invCheck.check (pref (tape e id
      (InvariantsUniversality.Effective.KW922Eval.join s)) j) = true from
    Bool.false_ne_true (hm.symm.trans (this m))
  rw [inv_run]
  simp only [s,lane_join,array_flat]
  exact ⟨hv,hw,ht⟩

end IU922
