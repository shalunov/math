import NormCuts1796

/-! A Boolean test on arbitrary power-set rows, including malformed rows.
Its readback is precisely a rational seminorm with the required law. -/
noncomputable section
namespace IU1796.Selector
open Filter IU1794.Extension FixedCardinal.SectionHost
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {h : Closed M}

def midpoint {X : Type*} [AddCommGroup X] [Module ℚ X] (p : ℝ) (f : X → ℝ) :=
  ∀ x y, f ((1/2 : ℚ) • (x+y)) ^ p + f ((1/2 : ℚ) • (x-y)) ^ p ≤
    (f x ^ p + f y ^ p) / 2

def Code (h : Closed M) (G : Generic M C.{u}) (p : ℝ) (a : Row.{u}) :=
  ∃ f : Seminorm ℚ (carrier h), midpoint p f ∧ ∀ x : carrier h, Tracks G (a x.val) (f x)

def triangle (a : Row.{u}) (x y : Vec.{u}) :=
  cmp (a (x + y)) (work plusR (a x) (a y))

def homogeneous (a : Row.{u}) (q : ℚ) (x : Vec.{u}) :=
  let c := work mulR (constCut ‖q‖) (a x)
  cmp (a (q • x)) c ⊓ cmp c (a (q • x))

def lawValue (a : Row.{u}) (e : Cut.{u}) (x y : Vec.{u}) :=
  let f (i : Vec.{u}) := work powR (a i) e
  cmp (work plusR (f ((1/2 : ℚ) • (x+y))) (f ((1/2 : ℚ) • (x-y))))
    (work aveR (f x) (f y))

def accepted (a : Row.{u}) (e : Cut.{u}) : C.{u} :=
  (⨅ x, proper (a x)) ⊓ (⨅ x, ⨅ y, triangle a x y) ⊓
    (⨅ q, ⨅ x, homogeneous a q x) ⊓ (⨅ x, ⨅ y, lawValue a e x y)

theorem tests (a : Row.{u}) (e : Cut.{u}) :
    Truth (accepted a e) (fun M G =>
      (((∀ x, Has M x → G.holds (proper (a x))) ∧
      (∀ x, Has M x → ∀ y, Has M y → G.holds (triangle a x y))) ∧
      (∀ q x, Has M x → G.holds (homogeneous a q x))) ∧
      ∀ x, Has M x → ∀ y, Has M y → G.holds (lawValue a e x y)) :=
  (((Truth.allS fun x => Truth.atom (proper (a x))).and
    (Truth.allS fun x => Truth.allS fun y => Truth.atom (triangle a x y))).and
    (allCount fun q => Truth.allS fun x => Truth.atom (homogeneous a q x))).and
    (Truth.allS fun x => Truth.allS fun y => Truth.atom (lawValue a e x y))

variable {a : Row.{u}} {e : Cut.{u}} {p : ℝ}

lemma hom_read (t : Arithmetic G) (f : carrier h → ℝ)
    (read : ∀ x : carrier h, At G (a x.val) (f x)) (q : ℚ) (x : carrier h) :
    G.holds (homogeneous a q x.val) ↔ f (q • x) = ‖q‖ * f x := by
  have k := t.times (t.rat q) (read x)
  exact G.inf.trans (((t.le (read (q • x)) k).and (t.le k (read (q • x)))).trans
    le_antisymm_iff.symm)

lemma law_read (t : Arithmetic G) (f : carrier h → ℝ)
    (read : ∀ x : carrier h, At G (a x.val) (f x)) (pe : At G e p) (pos : 0 < p)
    (x y : carrier h) : G.holds (lawValue a e x.val y.val) ↔
    f ((1/2 : ℚ) • (x+y)) ^ p + f ((1/2 : ℚ) • (x-y)) ^ p ≤
        (f x ^ p + f y ^ p) / 2 := by
  have pw (i) := t.power (read i) pe pos
  exact t.le (t.plus (pw ((1/2 : ℚ) • (x+y))) (pw ((1/2 : ℚ) • (x-y))))
    (t.average (pw x) (pw y))

theorem accepted_iff :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ h : Closed M, ∀ a : Row.{u}, Has M a →
      ∀ e : Cut.{u}, ∀ p : ℝ, At G e p → 0 < p → (G.holds (accepted a e) ↔ Code h G p a) := by
  have z := tests.{u}
  unfold Truth at z
  filter_upwards [arithmetic.{u},diagonalS fun a : Row.{u} => (diagonalS (z a)).and
    (diagonalS fun i => has (a i))] with M tt k G h a ha e p ep hp
  have t := tt G
  obtain ⟨b,c⟩ := k _ ha
  rw [b _ ep.1 G]
  constructor
  · rintro ⟨⟨⟨ok,ad⟩,sm⟩,law⟩
    choose f r using fun x : carrier h => (t.valid _ (c _ x.property)).mp (ok _ x.property)
    have read (x : carrier h) : At G (a x.val) (f x) := ⟨c _ x.property,r x⟩
    have tri (x y : carrier h) : f (x+y) ≤ f x + f y :=
      (t.le (read (x+y)) (t.plus (read x) (read y))).mp (ad _ x.property _ y.property)
    have hom (q : ℚ) (x : carrier h) : f (q • x) = ‖q‖ * f x :=
      (hom_read t f read q x).mp (sm q _ x.property)
    exact ⟨Seminorm.of f tri hom,fun x y => (law_read t f read ep hp x y).mp
      (law _ x.property _ y.property),r⟩
  · rintro ⟨f,law,r⟩
    have read (x : carrier h) : At G (a x.val) (f x) := ⟨c _ x.property,r x⟩
    refine ⟨⟨⟨fun x hx => (t.valid _ (c x hx)).mpr ⟨_,r ⟨x,hx⟩⟩,?_⟩,?_⟩,?_⟩
    · intro x hx y hy
      let i : carrier h := ⟨x,hx⟩
      let j : carrier h := ⟨y,hy⟩
      exact (t.le (read (i+j)) (t.plus (read i) (read j))).mpr (map_add_le_add f i j)
    · intro q x hx
      exact (hom_read t f read q ⟨x,hx⟩).mpr (map_smul_eq_mul f _ _)
    · intro x hx y hy
      exact (law_read t f read ep hp ⟨x,hx⟩ ⟨y,hy⟩).mpr (law _ _)

end IU1796.Selector
