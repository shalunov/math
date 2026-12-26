module
public import IU157Languages

/-! Quantifier-free syntax of the five interval tests from §15.6.
The truth lemmas identify the tests with the actual predicates used by the
algebraic constructions, including the two characteristic-three cases. -/

@[expose] public section
open FirstOrder FirstOrder.Language
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Olive

namespace Syntax

private abbrev Tup (L : Language.{u,u}) (k n : ℕ) := Fin n → L.Term (Fin k × Fin n)

private def tests {L : Language.{u,u}} {n : ℕ}
    (f g : Tup L 2 n → Tup L 2 n → L.Formula (Fin 2 × Fin n))
    (h : Tup L 3 n → Tup L 3 n → Tup L 3 n → L.Formula (Fin 3 × Fin n)) :
    Tests L n where
  phi b := (if b then g else f) (fun i => .var (0,i)) (fun i => .var (1,i))
  psi := h (fun i => .var (0,i)) (fun i => .var (1,i)) (fun i => .var (2,i))

private theorem eqQF {L : Language.{u,u}} {α : Type} {x y : L.Term α} :
    (x.equal y).IsQF := .of_isAtomic (.equal _ _)

variable {α : Type}
private def gm (x y : groupLang.{u}.Term α) : groupLang.Term α :=
  .func GroupFn.mul ![x,y]
private def gi (x : groupLang.{u}.Term α) : groupLang.Term α :=
  .func GroupFn.inv ![x]
private def act (g x : groupLang.{u}.Term α) := gm (gm (gi g) x) g
private def conj (g x : groupLang.{u}.Term α) := gm (gm g x) (gi g)

private def c5 : Tests groupLang.{u} 5 := tests
  (fun x y => (act (y 4) (x 0)).equal (x 0))
  (fun x y => (act (x 4) (y 1)).equal (y 2) ⊓ (act (x 4) (y 3)).equal (y 3))
  (fun x y z => (conj (x 0) (z 3)).equal (conj (y 1) (z 3)) ⊓
    ((conj (y 1) (z 3)).equal (conj (y 2) (z 3))).not)

end Syntax
open Syntax

theorem conj_tests : ∃ p : Tests groupLang.{u} 5, p.QF ∧
    ∀ (M : Type u) [Group M], letI := groupStr M
      p.pair M = Conjugation.phi ∧ p.triple M = Conjugation.psi := by
  refine ⟨c5,⟨?_,.inf eqQF (.not eqQF)⟩,?_⟩
  · rintro (_|_)
    · exact eqQF
    · exact .inf eqQF eqQF
  intro M inst
  constructor
  · funext b x y
    cases b <;> simp only [Tests.pair,c5,tests,Bool.false_eq_true,ite_false,ite_true,
      Formula.realize_inf,Formula.realize_equal] <;> rfl
  · funext x y z
    simp only [Tests.triple,c5,tests,Formula.realize_inf,Formula.realize_not,Formula.realize_equal]
    rfl


namespace Syntax

/-- At the three blocks of four coordinates a control takes x,y to x',y'. -/
private def cube {L : Language.{u,u}}
    (op : L.Term (Fin 2 × Fin 13) → L.Term (Fin 2 × Fin 13) → L.Term (Fin 2 × Fin 13))
    (h : Tup L 3 13 → Tup L 3 13 → Tup L 3 13 → L.Formula (Fin 3 × Fin 13)) :
    Tests L 13 := tests
  (fun x y => (op (y 12) (x 0)).equal (x 2) ⊓ (op (y 12) (x 1)).equal (x 3))
  (fun x y => ((op (x 12) (y 4)).equal (y 6) ⊓ (op (x 12) (y 5)).equal (y 7)) ⊓
    ((op (x 12) (y 8)).equal (y 10) ⊓ (op (x 12) (y 9)).equal (y 11))) h

private def commute {α : Type} (x y : groupLang.{u}.Term α) : groupLang.Formula α :=
  (gm x y).equal (gm y x)

private def c13 : Tests groupLang.{u} 13 := cube act
  (fun a c d =>
    commute (gm (gm (a 0) (c 4)) (d 8)) (gm (gm (a 1) (c 5)) (d 9)) ⊓
    (commute (gm (gm (a 2) (c 6)) (d 10)) (gm (gm (a 3) (c 7)) (d 11))).not)

variable {α : Type}
private def br (x y : lieLang.{u}.Term α) : lieLang.Term α :=
  .func AddFn.mul ![x,y]
private def plus (x y : lieLang.{u}.Term α) : lieLang.Term α :=
  .func AddFn.add ![x,y]
private def lzero : lieLang.{u}.Term α := .func AddFn.zero Fin.elim0

private def d5 : Tests lieLang.{u} 5 := tests
  (fun x y => (br (y 4) (x 0)).equal lzero)
  (fun x y => (br (x 4) (y 1)).equal (y 2) ⊓ (br (x 4) (y 3)).equal lzero)
  (fun x y z => (br (x 0) (z 3)).equal (br (y 1) (z 3)) ⊓
    ((br (y 2) (z 3)).equal lzero).not)

private def d13 : Tests lieLang.{u} 13 := cube (fun g x => br x g)
  (fun a c d =>
    let x := plus (plus (a 0) (c 4)) (d 8)
    let y := plus (plus (a 1) (c 5)) (d 9)
    let x' := plus (plus (a 2) (c 6)) (d 10)
    let y' := plus (plus (a 3) (c 7)) (d 11)
    (br x y).equal lzero ⊓ ((plus (br x' y) (br x y')).equal lzero).not)

private def sm (x y : semiLang.{u}.Term α) : semiLang.Term α :=
  .func SemiFn.mul ![x,y]

private def s9 : Tests semiLang.{u} 9 := tests
  (fun x y => (sm (x 0) (y 6)).equal (x 1))
  (fun x y => (sm (y 2) (x 7)).equal (y 3) ⊓
    ((sm (x 6) (y 4)).equal (sm (x 7) (y 4)) ⊓ (sm (x 7) (y 4)).equal (sm (y 5) (x 8))))
  (fun x y z => (sm (x 0) (z 5)).equal (sm (y 2) (z 5)) ⊓
    ((sm (x 1) (z 4)).equal (sm (y 3) (z 4))).not)

end Syntax

theorem group_cube_tests : ∃ p : Tests groupLang.{u} 13, p.QF ∧
    ∀ (M : Type u) [Group M], letI := groupStr M
      p.pair M = Cube.Element.phi ∧ p.triple M = Cube.Element.psi := by
  refine ⟨c13,⟨?_,.inf eqQF (.not eqQF)⟩,?_⟩
  · rintro (_|_)
    · exact .inf eqQF eqQF
    · exact .inf (.inf eqQF eqQF) (.inf eqQF eqQF)
  intro M inst
  constructor
  · funext b x y
    cases b <;> simp only [Tests.pair,c13,cube,tests,Bool.false_eq_true,ite_false,ite_true,
      Formula.realize_inf,Formula.realize_equal] <;> rfl
  · funext x y z
    simp only [Tests.triple,c13,cube,tests,commute,Formula.realize_inf,Formula.realize_not,
      Formula.realize_equal]
    rfl

theorem deriv_tests : ∃ p : Tests lieLang.{u} 5, p.QF ∧
    ∀ (M : Type u) [LieRing M], letI := lieStr M
      p.pair M = Derivation.phi ∧ p.triple M = Derivation.psi := by
  refine ⟨d5,⟨?_,.inf eqQF (.not eqQF)⟩,?_⟩
  · rintro (_|_)
    · exact eqQF
    · exact .inf eqQF eqQF
  intro M inst
  constructor
  · funext b x y
    cases b <;> simp only [Tests.pair,d5,tests,Bool.false_eq_true,ite_false,ite_true,
      Formula.realize_inf,Formula.realize_equal] <;> rfl
  · funext x y z
    simp only [Tests.triple,d5,tests,Formula.realize_inf,Formula.realize_not,Formula.realize_equal]
    rfl

theorem lie_cube_tests : ∃ p : Tests lieLang.{u} 13, p.QF ∧
    ∀ (M : Type u) [LieRing M], letI := lieStr M
      p.pair M = Cube.phi ∧ p.triple M = Cube.psi := by
  refine ⟨d13,⟨?_,.inf eqQF (.not eqQF)⟩,?_⟩
  · rintro (_|_)
    · exact .inf eqQF eqQF
    · exact .inf (.inf eqQF eqQF) (.inf eqQF eqQF)
  intro M inst
  constructor
  · funext b x y
    cases b <;> simp only [Tests.pair,d13,cube,tests,Bool.false_eq_true,ite_false,ite_true,
      Formula.realize_inf,Formula.realize_equal] <;> rfl
  · funext x y z
    simp only [Tests.triple,d13,cube,tests,Formula.realize_inf,Formula.realize_not,
      Formula.realize_equal]
    rfl

theorem assoc_tests : ∃ p : Tests semiLang.{u} 9, p.QF ∧
    ∀ (M : Type u) [Semigroup M], letI := semiStr M
      p.pair M = assocPhi ∧ p.triple M = assocPsi := by
  refine ⟨s9,⟨?_,.inf eqQF (.not eqQF)⟩,?_⟩
  · rintro (_|_)
    · exact eqQF
    · exact .inf eqQF (.inf eqQF eqQF)
  intro M inst
  constructor
  · funext b x y
    cases b <;> simp only [Tests.pair,s9,tests,Bool.false_eq_true,ite_false,ite_true,
      Formula.realize_inf,Formula.realize_equal] <;> rfl
  · funext x y z
    simp only [Tests.triple,s9,tests,Formula.realize_inf,Formula.realize_not,Formula.realize_equal]
    rfl

#print axioms conj_tests
#print axioms group_cube_tests
#print axioms deriv_tests
#print axioms lie_cube_tests
#print axioms assoc_tests

end IU.Root.Ch17.JointGroups.Boundary.Olive

