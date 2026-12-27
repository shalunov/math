import IU1077SeedMonodromy
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence
variable {G : Type} [Group G] {f : E →* G}

def reversed (f : E →* G) (r : List (Dart f)) := r.reverse.map (flip f)
theorem reverse_join (p q : List (Dart f)) :
    reversed f (p++q) = reversed f q ++ reversed f p := by
  simp only [reversed,List.reverse_append,List.map_append]

theorem Travel.reverse {x y : Node f} {r} (h : Travel f x y r) :
    Travel f y x (reversed f r) := by
  induction h with
  | idle => exact .idle _
  | step e s g =>
    cases s
    · exact .step e true g
    exact .step e false g
  | chain _ _ ip iq => rw [reverse_join]; exact .chain iq ip

theorem Travel.undo {x y : Node f} {r} (h : Travel f x y r) :
    Move f y y (reversed f r ++ r) [] := by
  induction h with
  | idle => exact .same (.idle _)
  | step e s g =>
    cases s
    · exact .cancel e true g
    exact .cancel e false g
  | chain hp hq ip iq =>
    have hm := Move.chain (Move.chain (.same hq.reverse) ip) (.same hq)
    simp only [List.append_assoc,List.nil_append] at hm
    rw [reverse_join,List.append_assoc]
    exact .trans hm iq

def inverseLoop (p : Loop) : Loop := ⟨reversed ρ p.val,p.property.reverse⟩

theorem inverse_mul (p : Loop) :
    concatenateClasses (classOf (inverseLoop p)) (classOf p) = classOf emptyLoop :=
  Quotient.sound (s := loopSetoid) (a := concatenateLoops (inverseLoop p) p)
    (b := emptyLoop) p.property.undo

def inverseClass (p : Fundamental) : Fundamental :=
  classOf (inverseLoop (Quotient.out (s := loopSetoid) p))

/-- Multiplication is concatenation, the identity is the constant
edge path and inversion is represented by the reversed edge list. -/
instance : Group Fundamental where
  one := classOf emptyLoop
  mul := concatenateClasses
  inv := inverseClass
  one_mul p := hol_bijective.1 (by
    change hol (concatenateClasses (classOf emptyLoop) p) = hol p
    rw [hol_mul,show hol (classOf emptyLoop) = 1 from terminal_empty,one_mul])
  mul_one p := hol_bijective.1 (by
    change hol (concatenateClasses p (classOf emptyLoop)) = hol p
    rw [hol_mul,show hol (classOf emptyLoop) = 1 from terminal_empty,mul_one])
  mul_assoc p q r := hol_bijective.1 (by
    change hol (concatenateClasses (concatenateClasses p q) r) = hol (concatenateClasses p (concatenateClasses q r))
    simp only [hol_mul,mul_assoc])
  inv_mul_cancel p := by
    let r := Quotient.out (s := loopSetoid) p
    have h : classOf r = p := Quotient.out_eq _
    have hi := inverse_mul r
    rw [h] at hi
    exact hi

/-- The fundamental group of the quotient by the original seed,
defined by vertex-based edge loops modulo elementary homotopy. -/
def seedIso : Fundamental ≃* Seed :=
  MulEquiv.ofBijective (MonoidHom.mk' hol hol_mul) hol_bijective

theorem lift_characterization (p : Loop) (g : Seed) :
    seedIso (classOf p) = g ↔
    ∃ r, Travel up origin (over g) r ∧ r.map projectEdge = p.val := by
  change terminal p = g ↔ stopAt p g
  exact ⟨fun h => h ▸ terminal_spec p,
    fun h => (endpoint_exists p).unique (terminal_spec p) h⟩

theorem trivial_loop (p : Loop) : Move ρ base base p.val [] ↔
    ∃ r, Travel up origin origin r ∧ r.map projectEdge = p.val := by
  have h := loops_iff p emptyLoop
  rw [terminal_empty] at h
  exact h.trans (lift_characterization p 1)

end Incidence

end
end IU1077.Cap.Development
