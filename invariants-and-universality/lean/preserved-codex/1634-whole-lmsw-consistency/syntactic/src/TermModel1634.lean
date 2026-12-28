import Henkin1634

/-! The truth lemma uses all elements of the quotient, including as parameters
in both schemes. There is no external well-foundedness restriction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Syntax
open IU16410 IU16410.Hull

variable {T : Theory}
namespace Branch
variable (B : Branch T)

def name (t : Term) : B.structureOf.obj := Quotient.mk B.rel t
def assign (s : Env) : Asn B.structureOf := fun i => B.name (look s i)

theorem onto : Function.Surjective B.name := by
  intro x
  exact Quotient.exists_rep (s:=B.rel) x

theorem val (s : Env) (t : Term) :
    t.val B.structureOf (B.assign s) = B.name (subst s t) := by
  induction t <;> simp only [Term.val,subst, *] <;> rfl

theorem extend (t : Term) (s : Env) : B.assign (t::s) = push (B.name t) (B.assign s) := by
  funext i
  cases i <;> rfl

theorem arrow (p q : Test) (s : Env) :
    B.yes (.arr p q s) ↔ (B.yes (ask s p) → B.yes (ask s q)) := by
  constructor
  · intro h k
    by_contra n
    exact B.avoid (.mp p q s)
      (by simp only [List.forall_mem_cons,B.no]; exact ⟨h,k,n,by simp⟩)
  · intro h
    by_contra n
    have k : B.yes (ask s p) := by
      by_contra k
      exact B.avoid (.left p q s)
        (by simp only [List.forall_mem_cons,B.no]; exact ⟨n,k,by simp⟩)
    exact B.avoid (.right p q s)
      (by simp only [List.forall_mem_cons,B.no]; exact ⟨n,h k,by simp⟩)

theorem all_terms (p : Test) (s : Env) :
    B.yes (.every p s) ↔ ∀ t, B.yes (ask (t::s) p) := by
  constructor
  · intro h t
    by_contra n
    exact B.avoid (.instanceOf p s t)
      (by simp only [List.forall_mem_cons,B.no]; exact ⟨h,n,by simp⟩)
  · intro h
    by_contra n
    obtain ⟨t,ht⟩ := B.henkin p s n
    exact (B.no _).mp ht (h t)

theorem truth (p : Test) (s : Env) : B.yes (ask s p) ↔ p.eval B.structureOf (B.assign s) := by
  induction p generalizing s with
  | eq a b =>
    rw [Test.eval,B.val,B.val]
    exact ⟨fun h => Quotient.sound (s:=B.rel) h,fun h => Quotient.exact (s:=B.rel) h⟩
  | mem a b => rw [Test.eval,B.val,B.val]; rfl
  | bot => exact ⟨fun h => B.avoid .absurd (by simp only [List.forall_mem_cons]; exact ⟨h,by simp⟩),
      False.elim⟩
  | imp p q i j => rw [ask,B.arrow,i,j,Test.eval]
  | all p ih =>
    rw [ask,B.all_terms,Test.eval,B.onto.forall]
    exact forall_congr' fun t => by rw [ih,B.extend]

theorem realizes : Models B.structureOf T := by
  intro p hp v
  let s : Env := List.ofFn (fun i : Fin p.bound => (B.onto (v i)).choose)
  have hh : ∀ i, i < p.bound → B.assign s i = v i := by
    intro i hi
    simp only [assign,look,s,List.getElem?_ofFn,dite_eq_left hi,Option.getD_some]
    exact (B.onto (v i)).choose_spec
  exact (Test.agree p hh).mp ((B.truth p s).mp (B.force (.theory p s hp) (by simp)))

end Branch

theorem complete (h : Con T) : ∃ M : Sets.{0}, Models M T := by
  obtain ⟨B⟩ := saturate h
  exact ⟨B.structureOf,B.realizes⟩

theorem con_iff : Con T ↔ ∃ M : Sets.{0}, Models M T :=
  ⟨complete,fun ⟨_,m⟩ => con_of_model m⟩

end IU1634.Syntax
