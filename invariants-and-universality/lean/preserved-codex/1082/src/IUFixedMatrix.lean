import IUCanonical

/-!
The choice axiom is uniformization of a set relation on an arbitrary set.
Two ordinary Replacement instances curry the chosen relation.  The first
forms a row, and the second collects all rows.  The variables for the
index sets in these instances are ordinary first-order parameters.
One further Separation instance forms a restricted relational product.
-/

set_option autoImplicit false

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

namespace MatrixSchema

/-- Every set relation total on X contains the graph of a function on X. -/
def choiceAxiom : Formula :=
  (A fun X => A fun R => implies
    (Ab X fun x => E fun y => member (pack x y) R)
    (E fun F => both
      (Ab F fun e => both (member e R) (Eb X fun x => E fun y => equal e (pack x y)))
      (Ab X fun x => E fun y => both (member (pack x y) F)
        (A fun z => implies (member (pack x z) F) (equal z y))))) 0

def cell (F i j z : Tm) : Fm :=
  E fun v => both (member (pack (pack i j) v) F) (equal z (pack j v))

def row (F J i z : Tm) : Fm :=
  E fun g => both (equal z (pack i g))
    (A fun e => equiv (member e g) (Eb J fun j => cell F i j e))

def cellReplacement : Formula := (A fun F => A fun i => replaceBy (cell F i)) 0
def rowReplacement : Formula := (A fun F => A fun J => replaceBy (row F J)) 0

def restrictSeparation : Formula :=
  (A fun J => A fun C => A fun F => A fun S => A fun D =>
    separate D fun z => Eb J fun i => E fun w =>
      both (member (pack i w) F)
        (Eb C fun p => both (member (pack i p) S) (equal z (pack w p)))) 0

end MatrixSchema

open MatrixSchema

def matrixSentences : List Formula :=
  [choiceAxiom, cellReplacement, rowReplacement, restrictSeparation]

theorem matrixClosed (s : Formula) (hs : s ∈ matrixSentences) : s.Scoped 0 := by
  simp only [matrixSentences, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> decide

variable {M : ZFSet.{0}} (P : InternalForcing M)

private theorem right_bound {x y F : ZFSet.{0}} (h : pair x y ∈ F) :
    y ∈ sUnion (sUnion F) :=
  mem_sUnion.mpr ⟨{x, y}, mem_sUnion.mpr ⟨_, h, mem_pair.mpr (Or.inr rfl)⟩,
    mem_pair.mpr (Or.inr rfl)⟩

private theorem nat_of_omega {i : ZFSet.{0}} (hi : i ∈ ZFSet.omega) :
    ∃ n, nat n = i := by
  rw [omega_eq_nat_range] at hi
  exact ZFSet.mem_range.mp hi

include P in
/-- Transfer a single functional Replacement instance on ω to the exact
external graph, accounting for both directions of the internal specification. -/
theorem graph_of_replace (B : GroundBase M) (hw : ZFSet.omega ∈ M)
    (φ : ZFSet.{0} → ZFSet.{0} → Prop) (a : ℕ → ZFSet.{0})
    (rep : CheckFormula.Replace M φ) (ha : ∀ i, a i ∈ M)
    (hspec : ∀ i z, z ∈ M → (φ (nat i) z ↔ z = pair (nat i) (a i))) :
    graph a ∈ M := by
  have hp (i : ℕ) : pair (nat i) (a i) ∈ M := B.pair (P.down hw (nat_omega i)) (ha i)
  have func : ∀ x ∈ ZFSet.omega, ∃ y ∈ M, φ x y ∧ ∀ z ∈ M, φ x z → z = y := by
    intro x hx
    obtain ⟨i, rfl⟩ := nat_of_omega hx
    exact ⟨_, hp i, (hspec i _ (hp i)).mpr rfl, fun z hz => (hspec i z hz).mp⟩
  obtain ⟨g, hg, e⟩ := rep _ hw func
  suffices g = graph a by rwa [← this]
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    have hm := P.down hg hz
    obtain ⟨x, hx, hxz⟩ := (e _ hm).mp hz
    obtain ⟨i, rfl⟩ := nat_of_omega hx
    exact ZFSet.mem_range.mpr ⟨i, ((hspec i z hm).mp hxz).symm⟩
  · intro hz
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
    exact (e _ (hp i)).mpr ⟨_, nat_omega i, (hspec i _ (hp i)).mpr rfl⟩

namespace MatrixSchema

private def Cell (M F i j z : ZFSet.{0}) : Prop :=
  ∃ v ∈ M, pair (pair i j) v ∈ F ∧ z = pair j v

private def Row (M F J i z : ZFSet.{0}) : Prop :=
  ∃ g ∈ M, z = pair i g ∧ ∀ e ∈ M, e ∈ g ↔ ∃ j ∈ J, Cell M F i j e

private def Uniformize (M : ZFSet.{0}) : Prop :=
  ∀ X ∈ M, ∀ R ∈ M, (∀ x ∈ X, ∃ y ∈ M, pair x y ∈ R) →
    ∃ F ∈ M, (∀ e ∈ F, e ∈ R ∧ ∃ x ∈ X, ∃ y ∈ M, e = pair x y) ∧
      ∀ x ∈ X, ∃ y ∈ M, pair x y ∈ F ∧ ∀ z ∈ M, pair x z ∈ F → z = y

include P in
private theorem row_spec (F : ZFSet.{0}) (i : ℕ) (a : ℕ → ZFSet.{0})
    (hg : graph a ∈ M)
    (cell_spec : ∀ j z, z ∈ M → (Cell M F (nat i) (nat j) z ↔ z = pair (nat j) (a j)))
    (z : ZFSet.{0}) : Row M F ZFSet.omega (nat i) z ↔ z = pair (nat i) (graph a) := by
  have he (e : ZFSet.{0}) (hm : e ∈ M) :
      e ∈ graph a ↔ ∃ j ∈ ZFSet.omega, Cell M F (nat i) j e := by
    constructor
    · intro h
      obtain ⟨j, hj⟩ := ZFSet.mem_range.mp h
      exact ⟨_, nat_omega j, (cell_spec j e hm).mpr hj.symm⟩
    · rintro ⟨x, hx, hc⟩
      obtain ⟨j, rfl⟩ := nat_of_omega hx
      exact ZFSet.mem_range.mpr ⟨j, ((cell_spec j e hm).mp hc).symm⟩
  constructor
  · rintro ⟨g, hgm, rfl, h⟩
    have eq : g = graph a := by
      apply ZFSet.ext
      intro e
      constructor
      · intro hge
        have hm := P.down hgm hge
        exact (he e hm).mpr ((h e hm).mp hge)
      · intro hae
        have hm := P.down hg hae
        exact (h e hm).mpr ((he e hm).mp hae)
    rw [eq]
  · exact fun e => ⟨_, hg, e, he⟩

end MatrixSchema

include P in
/-- Use the general choice axiom on ω × ω.  Both the chosen values
and the graphs of all rows are obtained in the same transitive set. -/
theorem matrix_of_sentences (hM : ModelsGround M)
    (h : ∀ s ∈ matrixSentences, s.Realize M []) (hw : ZFSet.omega ∈ M) :
    RandomRaw.MatrixChoice M := by
  have ev (s : Formula) (hs : s ∈ matrixSentences) : s.eval M [] :=
    (realize_iff P (hM.base P) s (matrixClosed s hs)).mp (h s hs)
  have ac : Uniformize M := ev choiceAxiom (by simp [matrixSentences])
  have rc : ∀ F ∈ M, ∀ i ∈ M, CheckFormula.Replace M (Cell M F i) :=
    ev cellReplacement (by simp [matrixSentences])
  have rr : ∀ F ∈ M, ∀ J ∈ M, CheckFormula.Replace M (Row M F J) :=
    ev rowReplacement (by simp [matrixSentences])
  have B := groundBase P (hM.base P)
  intro H hH ht
  have total : ∀ x ∈ prod ZFSet.omega ZFSet.omega, ∃ y ∈ M, pair x y ∈ H := by
    intro x hx
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod.mp hx
    obtain ⟨n, rfl⟩ := nat_of_omega hi
    obtain ⟨k, rfl⟩ := nat_of_omega hj
    obtain ⟨p, hp⟩ := ht n k
    exact ⟨p, P.down (B.sUnion (B.sUnion hH)) (right_bound hp), hp⟩
  obtain ⟨F, hF, hsub, hf⟩ := ac _ (B.prod hw hw) _ hH total
  choose a ha haF hu using fun n k : ℕ =>
    hf _ (pair_mem_prod.mpr ⟨nat_omega n, nat_omega k⟩)
  have cell_spec (i j : ℕ) (z : ZFSet.{0}) (_ : z ∈ M) :
      Cell M F (nat i) (nat j) z ↔ z = pair (nat j) (a i j) := by
    constructor
    · rintro ⟨v, hv, he, rfl⟩
      rw [hu i j v hv he]
    · exact fun e => ⟨_, ha i j, haF i j, e⟩
  have rows (i : ℕ) : graph (a i) ∈ M :=
    graph_of_replace P B hw _ _ (rc _ hF _ (P.down hw (nat_omega i))) (ha i) (cell_spec i)
  refine ⟨a, ?_, fun i j => (hsub _ (haF i j)).1⟩
  exact graph_of_replace P B hw _ _ (rr _ hF _ hw) rows
    (fun i z _ => row_spec P F i (a i) (rows i) (cell_spec i) z)

include P in
/-- The second coordinates of F lie in its double union.  This supplies
a set bound for Separation even when F is not a function. -/
theorem restrict_of_sentences (hM : ModelsGround M)
    (h : ∀ s ∈ matrixSentences, s.Realize M []) (hw : ZFSet.omega ∈ M) :
    RandomRaw.Restrict M := by
  have hs : restrictSeparation ∈ matrixSentences := by simp [matrixSentences]
  have sep : ∀ J ∈ M, ∀ C ∈ M, ∀ F ∈ M, ∀ S ∈ M, ∀ D ∈ M,
      DecisionFormula.Separate M D (fun z =>
        ∃ i ∈ J, ∃ w ∈ M, pair i w ∈ F ∧ ∃ p ∈ C, pair i p ∈ S ∧ z = pair w p) :=
    (realize_iff P (hM.base P) _ (matrixClosed _ hs)).mp (h _ hs)
  have B := groundBase P (hM.base P)
  intro C hC F hF S hS
  obtain ⟨T, hT, ht⟩ := sep _ hw _ hC _ hF _ hS _ (B.prod (B.sUnion (B.sUnion hF)) hC)
  refine ⟨T, hT, fun z hz => (ht z hz).trans ?_⟩
  refine ⟨And.right, fun e => ⟨?_, e⟩⟩
  obtain ⟨i, _, w, _, hiw, p, hp, _, rfl⟩ := e
  exact pair_mem_prod.mpr ⟨right_bound hiw, hp⟩

end IU1082.Conventional
