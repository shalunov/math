import IU822Statement
import IU822Rows

noncomputable section
open FirstOrder FirstOrder.Language
namespace IU822Internal.Form
open SyntaxZF Oracle DiagProb
variable {α : Type}
universe u
variable {M : Type u} [L.Structure M]

def fand (p q : L.Formula α) := p ⊓ q
def forr (p q : L.Formula α) := p ⊔ q
def fimp (p q : L.Formula α) := p.imp q
def fiff (p q : L.Formula α) := p.iff q
def fnot (p : L.Formula α) := p.not

def f_pairSet (p x y : α) : L.Formula α :=
  every (fiff (atom (.inr ()) (.inl p)) (forr (same (.inr ()) (.inl x)) (same (.inr ()) (.inl y))))

theorem realize_pairSet (p x y : α) (valuation : α → M) :
    (f_pairSet p x y).Realize valuation ↔ pairSet (valuation p) (valuation x) (valuation y) := by
  simp only [f_pairSet, every_iff, fiff, Formula.realize_iff, atom_iff, forr, Formula.realize_sup, same_iff, Sum.elim_inl, Sum.elim_inr, pairSet]

def f_orderedPair (p x y : α) : L.Formula α :=
  someOne (someOne (fand (f_pairSet (.inl (.inr ())) (.inl (.inl x)) (.inl (.inl x))) (fand (f_pairSet (.inr ()) (.inl (.inl x)) (.inl (.inl y))) (f_pairSet (.inl (.inl p)) (.inl (.inr ())) (.inr ())))))

theorem realize_orderedPair (p x y : α) (valuation : α → M) :
    (f_orderedPair p x y).Realize valuation ↔ orderedPair (valuation p) (valuation x) (valuation y) := by
  simp only [f_orderedPair, someOne_iff, fand, Formula.realize_inf, realize_pairSet, Sum.elim_inl, Sum.elim_inr, orderedPair]

def f_sub (x y : α) : L.Formula α :=
  every (fimp (atom (.inr ()) (.inl x)) (atom (.inr ()) (.inl y)))

theorem realize_sub (x y : α) (valuation : α → M) :
    (f_sub x y).Realize valuation ↔ sub (valuation x) (valuation y) := by
  simp only [f_sub, every_iff, fimp, Formula.realize_imp, atom_iff, Sum.elim_inl, Sum.elim_inr, sub]

def f_zero (x : α) : L.Formula α :=
  every (fnot (atom (.inr ()) (.inl x)))

theorem realize_zero (x : α) (valuation : α → M) :
    (f_zero x).Realize valuation ↔ zero (valuation x) := by
  simp only [f_zero, every_iff, fnot, Formula.realize_not, atom_iff, Sum.elim_inl, Sum.elim_inr, zero]

def f_succ (x y : α) : L.Formula α :=
  every (fiff (atom (.inr ()) (.inl y)) (forr (atom (.inr ()) (.inl x)) (same (.inr ()) (.inl x))))

theorem realize_succ (x y : α) (valuation : α → M) :
    (f_succ x y).Realize valuation ↔ succ (valuation x) (valuation y) := by
  simp only [f_succ, every_iff, fiff, Formula.realize_iff, atom_iff, forr, Formula.realize_sup, same_iff, Sum.elim_inl, Sum.elim_inr, succ]

def f_inductiveSet (a : α) : L.Formula α :=
  fand (someOne (fand (f_zero (.inr ())) (atom (.inr ()) (.inl a)))) (every (fimp (atom (.inr ()) (.inl a)) (someOne (fand (f_succ (.inl (.inr ())) (.inr ())) (atom (.inr ()) (.inl (.inl a)))))))

theorem realize_inductiveSet (a : α) (valuation : α → M) :
    (f_inductiveSet a).Realize valuation ↔ inductiveSet (valuation a) := by
  simp only [f_inductiveSet, fand, Formula.realize_inf, someOne_iff, realize_zero, atom_iff, every_iff, fimp, Formula.realize_imp, realize_succ, Sum.elim_inl, Sum.elim_inr, inductiveSet]

def f_omega (w : α) : L.Formula α :=
  fand (f_inductiveSet w) (every (fimp (f_inductiveSet (.inr ())) (f_sub (.inl w) (.inr ()))))

theorem realize_omega (w : α) (valuation : α → M) :
    (f_omega w).Realize valuation ↔ omega (valuation w) := by
  simp only [f_omega, fand, Formula.realize_inf, realize_inductiveSet, every_iff, fimp, Formula.realize_imp, realize_sub, Sum.elim_inl, Sum.elim_inr, omega]

def f_nat (x : α) : L.Formula α :=
  someOne (fand (f_omega (.inr ())) (atom (.inl x) (.inr ())))

theorem realize_nat (x : α) (valuation : α → M) :
    (f_nat x).Realize valuation ↔ nat (valuation x) := by
  simp only [f_nat, someOne_iff, fand, Formula.realize_inf, realize_omega, atom_iff, Sum.elim_inl, Sum.elim_inr, nat]

def f_bit (x : α) : L.Formula α :=
  forr (f_zero x) (someOne (fand (f_zero (.inr ())) (f_succ (.inr ()) (.inl x))))

theorem realize_bit (x : α) (valuation : α → M) :
    (f_bit x).Realize valuation ↔ bit (valuation x) := by
  simp only [f_bit, forr, Formula.realize_sup, realize_zero, someOne_iff, fand, Formula.realize_inf, realize_succ, Sum.elim_inl, Sum.elim_inr, bit]

def f_app (f x y : α) : L.Formula α :=
  someOne (fand (f_orderedPair (.inr ()) (.inl x) (.inl y)) (atom (.inr ()) (.inl f)))

theorem realize_app (f x y : α) (valuation : α → M) :
    (f_app f x y).Realize valuation ↔ app (valuation f) (valuation x) (valuation y) := by
  simp only [f_app, someOne_iff, fand, Formula.realize_inf, realize_orderedPair, atom_iff, Sum.elim_inl, Sum.elim_inr, app]

def f_graph (f a b : α) : L.Formula α :=
  fand (every (fimp (atom (.inr ()) (.inl f)) (someOne (someOne (fand (atom (.inl (.inr ())) (.inl (.inl (.inl a)))) (fand (atom (.inr ()) (.inl (.inl (.inl b)))) (f_orderedPair (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())))))))) (every (fimp (atom (.inr ()) (.inl a)) (uniqueOne (f_app (.inl (.inl f)) (.inl (.inr ())) (.inr ())))))

theorem realize_graph (f a b : α) (valuation : α → M) :
    (f_graph f a b).Realize valuation ↔ graph (valuation f) (valuation a) (valuation b) := by
  simp only [f_graph, fand, Formula.realize_inf, every_iff, fimp, Formula.realize_imp, atom_iff, someOne_iff, realize_orderedPair, uniqueOne_iff, realize_app, Sum.elim_inl, Sum.elim_inr, graph]

def f_isTwo (t : α) : L.Formula α :=
  every (fiff (atom (.inr ()) (.inl t)) (f_bit (.inr ())))

theorem realize_isTwo (t : α) (valuation : α → M) :
    (f_isTwo t).Realize valuation ↔ isTwo (valuation t) := by
  simp only [f_isTwo, every_iff, fiff, Formula.realize_iff, atom_iff, realize_bit, Sum.elim_inl, Sum.elim_inr, isTwo]

def f_binary (r : α) : L.Formula α :=
  someOne (someOne (fand (f_omega (.inl (.inr ()))) (fand (f_isTwo (.inr ())) (f_graph (.inl (.inl r)) (.inl (.inr ())) (.inr ())))))

theorem realize_binary (r : α) (valuation : α → M) :
    (f_binary r).Realize valuation ↔ binary (valuation r) := by
  simp only [f_binary, someOne_iff, fand, Formula.realize_inf, realize_omega, realize_isTwo, realize_graph, Sum.elim_inl, Sum.elim_inr, binary]

def f_baire (z : α) : L.Formula α :=
  someOne (fand (f_omega (.inr ())) (f_graph (.inl z) (.inr ()) (.inr ())))

theorem realize_baire (z : α) (valuation : α → M) :
    (f_baire z).Realize valuation ↔ baire (valuation z) := by
  simp only [f_baire, someOne_iff, fand, Formula.realize_inf, realize_omega, realize_graph, Sum.elim_inl, Sum.elim_inr, baire]

def f_add (x y z : α) : L.Formula α :=
  someOne (someOne (someOne (someOne (fand (f_omega (.inl (.inl (.inl (.inr ()))))) (fand (atom (.inl (.inl (.inl (.inl x)))) (.inl (.inl (.inl (.inr ()))))) (fand (atom (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inl (.inr ()))))) (fand (atom (.inl (.inl (.inl (.inl z)))) (.inl (.inl (.inl (.inr ()))))) (fand (f_succ (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inr ())))) (fand (f_zero (.inl (.inr ()))) (fand (f_graph (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inr ()))))) (fand (f_app (.inr ()) (.inl (.inr ())) (.inl (.inl (.inl (.inl x))))) (fand (f_app (.inr ()) (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inl (.inl z))))) (every (fimp (atom (.inr ()) (.inl (.inl (.inl (.inl (.inl y)))))) (someOne (someOne (someOne (fand (f_succ (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (fand (f_app (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (fand (f_app (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ()))) (.inr ())) (f_succ (.inl (.inr ())) (.inr ()))))))))))))))))))))))

theorem realize_add (x y z : α) (valuation : α → M) :
    (f_add x y z).Realize valuation ↔ add (valuation x) (valuation y) (valuation z) := by
  simp only [f_add, someOne_iff, fand, Formula.realize_inf, realize_omega, atom_iff, realize_succ, realize_zero, realize_graph, realize_app, every_iff, fimp, Formula.realize_imp, Sum.elim_inl, Sum.elim_inr, add]

def f_mul (x y z : α) : L.Formula α :=
  someOne (someOne (someOne (someOne (fand (f_omega (.inl (.inl (.inl (.inr ()))))) (fand (atom (.inl (.inl (.inl (.inl x)))) (.inl (.inl (.inl (.inr ()))))) (fand (atom (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inl (.inr ()))))) (fand (atom (.inl (.inl (.inl (.inl z)))) (.inl (.inl (.inl (.inr ()))))) (fand (f_succ (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inr ())))) (fand (f_zero (.inl (.inr ()))) (fand (f_graph (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inr ()))))) (fand (f_app (.inr ()) (.inl (.inr ())) (.inl (.inr ()))) (fand (f_app (.inr ()) (.inl (.inl (.inl (.inl y)))) (.inl (.inl (.inl (.inl z))))) (every (fimp (atom (.inr ()) (.inl (.inl (.inl (.inl (.inl y)))))) (someOne (someOne (someOne (fand (f_succ (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (fand (f_app (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (fand (f_app (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ()))) (.inr ())) (f_add (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl x)))))))) (.inr ()))))))))))))))))))))))

theorem realize_mul (x y z : α) (valuation : α → M) :
    (f_mul x y z).Realize valuation ↔ mul (valuation x) (valuation y) (valuation z) := by
  simp only [f_mul, someOne_iff, fand, Formula.realize_inf, realize_omega, atom_iff, realize_succ, realize_zero, realize_graph, realize_app, every_iff, fimp, Formula.realize_imp, realize_add, Sum.elim_inl, Sum.elim_inr, mul]

def f_partialGraph (f : α) : L.Formula α :=
  fand (every (fimp (atom (.inr ()) (.inl f)) (someOne (someOne (fand (f_nat (.inl (.inr ()))) (fand (f_nat (.inr ())) (f_orderedPair (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())))))))) (every (every (every (fimp (f_app (.inl (.inl (.inl f))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (fimp (f_app (.inl (.inl (.inl f))) (.inl (.inl (.inr ()))) (.inr ())) (same (.inl (.inr ())) (.inr ())))))))

theorem realize_partialGraph (f : α) (valuation : α → M) :
    (f_partialGraph f).Realize valuation ↔ partialGraph (valuation f) := by
  simp only [f_partialGraph, fand, Formula.realize_inf, every_iff, fimp, Formula.realize_imp, atom_iff, someOne_iff, realize_nat, realize_orderedPair, realize_app, same_iff, Sum.elim_inl, Sum.elim_inr, partialGraph]

def f_pairCode (a b p : α) : L.Formula α :=
  fand (f_nat a) (fand (f_nat b) (fand (f_nat p) (forr (fand (atom a b) (someOne (fand (f_mul (.inl b) (.inl b) (.inr ())) (f_add (.inr ()) (.inl a) (.inl p))))) (fand (fnot (atom a b)) (someOne (someOne (fand (f_mul (.inl (.inl a)) (.inl (.inl a)) (.inl (.inr ()))) (fand (f_add (.inl (.inr ())) (.inl (.inl a)) (.inr ())) (f_add (.inr ()) (.inl (.inl b)) (.inl (.inl p)))))))))))

theorem realize_pairCode (a b p : α) (valuation : α → M) :
    (f_pairCode a b p).Realize valuation ↔ pairCode (valuation a) (valuation b) (valuation p) := by
  simp only [f_pairCode, fand, Formula.realize_inf, realize_nat, forr, Formula.realize_sup, atom_iff, someOne_iff, realize_mul, realize_add, fnot, Formula.realize_not, Sum.elim_inl, Sum.elim_inr, pairCode]

def f_precRun (f h p y : α) : L.Formula α :=
  someOne (someOne (someOne (someOne (someOne (someOne (someOne (fand (f_pairCode (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl p)))))))) (fand (f_zero (.inl (.inl (.inl (.inl (.inr ())))))) (fand (f_omega (.inl (.inl (.inl (.inr ()))))) (fand (f_succ (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inr ())))) (fand (f_graph (.inl (.inr ())) (.inl (.inl (.inr ()))) (.inl (.inl (.inl (.inr ()))))) (fand (f_app (.inl (.inl (.inl (.inl (.inl (.inl (.inl f))))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inr ())) (fand (f_app (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inr ()))))) (.inr ())) (fand (f_app (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inl y)))))))) (every (fimp (atom (.inr ()) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (someOne (someOne (someOne (someOne (someOne (fand (f_succ (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ())))))) (fand (f_app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inr ()))))) (fand (f_app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ())))) (fand (f_pairCode (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (fand (f_pairCode (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))))))) (.inl (.inr ())) (.inr ())) (f_app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl h))))))))))))) (.inr ()) (.inl (.inl (.inr ()))))))))))))))))))))))))))))))

theorem realize_precRun (f h p y : α) (valuation : α → M) :
    (f_precRun f h p y).Realize valuation ↔ precRun (valuation f) (valuation h) (valuation p) (valuation y) := by
  simp only [f_precRun, someOne_iff, fand, Formula.realize_inf, realize_pairCode, realize_zero, realize_omega, realize_succ, realize_graph, realize_app, every_iff, fimp, Formula.realize_imp, atom_iff, Sum.elim_inl, Sum.elim_inr, precRun]

def f_searchRun (f a n : α) : L.Formula α :=
  someOne (someOne (someOne (someOne (fand (f_succ (.inl (.inl (.inl (.inl n)))) (.inl (.inl (.inl (.inr ()))))) (fand (f_omega (.inl (.inl (.inr ())))) (fand (f_graph (.inl (.inr ())) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (fand (f_zero (.inr ())) (fand (f_app (.inl (.inr ())) (.inl (.inl (.inl (.inl n)))) (.inr ())) (fand (every (fimp (atom (.inr ()) (.inl (.inl (.inl (.inl (.inr ())))))) (someOne (someOne (fand (f_pairCode (.inl (.inl (.inl (.inl (.inl (.inl (.inl a))))))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (fand (f_app (.inl (.inl (.inl (.inl (.inl (.inl (.inl f))))))) (.inl (.inr ())) (.inr ())) (f_app (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ()))) (.inr ())))))))) (every (fimp (atom (.inr ()) (.inl (.inl (.inl (.inl (.inl n)))))) (fnot (f_app (.inl (.inl (.inr ()))) (.inr ()) (.inl (.inr ())))))))))))))))

theorem realize_searchRun (f a n : α) (valuation : α → M) :
    (f_searchRun f a n).Realize valuation ↔ searchRun (valuation f) (valuation a) (valuation n) := by
  simp only [f_searchRun, someOne_iff, fand, Formula.realize_inf, realize_succ, realize_omega, realize_graph, realize_zero, realize_app, every_iff, fimp, Formula.realize_imp, atom_iff, realize_pairCode, fnot, Formula.realize_not, Sum.elim_inl, Sum.elim_inr, searchRun]

def f_basic (g : α) : L.Formula α :=
  forr (fand (f_partialGraph g) (every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_nat (.inr ())) (fiff (f_app (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (f_zero (.inr ())))))))) (forr (fand (f_partialGraph g) (every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_nat (.inr ())) (fiff (f_app (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (f_succ (.inl (.inr ())) (.inr ())))))))) (forr (fand (f_partialGraph g) (every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_nat (.inr ())) (fiff (f_app (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (someOne (f_pairCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inr ()))))))))))) (fand (f_partialGraph g) (every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_nat (.inr ())) (fiff (f_app (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (someOne (f_pairCode (.inr ()) (.inl (.inr ())) (.inl (.inl (.inr ())))))))))))))

theorem realize_basic (g : α) (valuation : α → M) :
    (f_basic g).Realize valuation ↔ basic (valuation g) := by
  simp only [f_basic, forr, Formula.realize_sup, fand, Formula.realize_inf, realize_partialGraph, every_iff, fimp, Formula.realize_imp, realize_nat, fiff, Formula.realize_iff, realize_app, realize_zero, realize_succ, someOne_iff, realize_pairCode, Sum.elim_inl, Sum.elim_inr, basic, realizes]

def f_combine (f h g : α) : L.Formula α :=
  forr (fand (f_partialGraph g) (every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_nat (.inr ())) (fiff (f_app (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (someOne (someOne (fand (f_app (.inl (.inl (.inl (.inl f)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (fand (f_app (.inl (.inl (.inl (.inl h)))) (.inl (.inl (.inl (.inr ())))) (.inr ())) (f_pairCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inr ())))))))))))))) (forr (fand (f_partialGraph g) (every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_nat (.inr ())) (fiff (f_app (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (someOne (fand (f_app (.inl (.inl (.inl h))) (.inl (.inl (.inr ()))) (.inr ())) (f_app (.inl (.inl (.inl f))) (.inr ()) (.inl (.inr ()))))))))))) (fand (f_partialGraph g) (every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_nat (.inr ())) (fiff (f_app (.inl (.inl g)) (.inl (.inr ())) (.inr ())) (f_precRun (.inl (.inl f)) (.inl (.inl h)) (.inl (.inr ())) (.inr ())))))))))

theorem realize_combine (f h g : α) (valuation : α → M) :
    (f_combine f h g).Realize valuation ↔ combine (valuation f) (valuation h) (valuation g) := by
  simp only [f_combine, forr, Formula.realize_sup, fand, Formula.realize_inf, realize_partialGraph, every_iff, fimp, Formula.realize_imp, realize_nat, fiff, Formula.realize_iff, realize_app, someOne_iff, realize_pairCode, realize_precRun, Sum.elim_inl, Sum.elim_inr, combine, realizes]

def f_closed (C : α) : L.Formula α :=
  fand (every (fimp (f_basic (.inr ())) (atom (.inr ()) (.inl C)))) (fand (every (every (every (fimp (atom (.inl (.inl (.inr ()))) (.inl (.inl (.inl C)))) (fimp (f_partialGraph (.inl (.inl (.inr ())))) (fimp (atom (.inl (.inr ())) (.inl (.inl (.inl C)))) (fimp (f_partialGraph (.inl (.inr ()))) (fimp (f_combine (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (atom (.inr ()) (.inl (.inl (.inl C)))))))))))) (every (every (fimp (atom (.inl (.inr ())) (.inl (.inl C))) (fimp (f_partialGraph (.inl (.inr ()))) (fimp (fand (f_partialGraph (.inr ())) (every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_nat (.inr ())) (fiff (f_app (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (f_searchRun (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ())))))))) (atom (.inr ()) (.inl (.inl C)))))))))

theorem realize_closed (C : α) (valuation : α → M) :
    (f_closed C).Realize valuation ↔ closed (valuation C) := by
  simp only [f_closed, fand, Formula.realize_inf, every_iff, fimp, Formula.realize_imp, realize_basic, atom_iff, realize_partialGraph, realize_combine, realize_nat, fiff, Formula.realize_iff, realize_app, realize_searchRun, Sum.elim_inl, Sum.elim_inr, closed, realizes]

def f_recursiveIn (f oracle : α) : L.Formula α :=
  every (fimp (f_closed (.inr ())) (fimp (atom (.inl oracle) (.inr ())) (atom (.inl f) (.inr ()))))

theorem realize_recursiveIn (f oracle : α) (valuation : α → M) :
    (f_recursiveIn f oracle).Realize valuation ↔ recursiveIn (valuation f) (valuation oracle) := by
  simp only [f_recursiveIn, every_iff, fimp, Formula.realize_imp, realize_closed, atom_iff, Sum.elim_inl, Sum.elim_inr, recursiveIn]

def f_turingLe (x y : α) : L.Formula α :=
  fand (f_binary x) (fand (f_binary y) (f_recursiveIn x y))

theorem realize_turingLe (x y : α) (valuation : α → M) :
    (f_turingLe x y).Realize valuation ↔ turingLe (valuation x) (valuation y) := by
  simp only [f_turingLe, fand, Formula.realize_inf, realize_binary, realize_recursiveIn, turingLe]

def f_degreeOf (d x : α) : L.Formula α :=
  fand (f_binary x) (every (fiff (atom (.inr ()) (.inl d)) (fand (f_turingLe (.inr ()) (.inl x)) (f_turingLe (.inl x) (.inr ())))))

theorem realize_degreeOf (d x : α) (valuation : α → M) :
    (f_degreeOf d x).Realize valuation ↔ degreeOf (valuation d) (valuation x) := by
  simp only [f_degreeOf, fand, Formula.realize_inf, realize_binary, every_iff, fiff, Formula.realize_iff, atom_iff, realize_turingLe, Sum.elim_inl, Sum.elim_inr, degreeOf]

def f_degree (d : α) : L.Formula α :=
  someOne (f_degreeOf (.inl d) (.inr ()))

theorem realize_degree (d : α) (valuation : α → M) :
    (f_degree d).Realize valuation ↔ degree (valuation d) := by
  simp only [f_degree, someOne_iff, realize_degreeOf, Sum.elim_inl, Sum.elim_inr, degree]

def f_above (d b : α) : L.Formula α :=
  someOne (fand (atom (.inr ()) (.inl d)) (f_turingLe (.inl b) (.inr ())))

theorem realize_above (d b : α) (valuation : α → M) :
    (f_above d b).Realize valuation ↔ above (valuation d) (valuation b) := by
  simp only [f_above, someOne_iff, fand, Formula.realize_inf, atom_iff, realize_turingLe, Sum.elim_inl, Sum.elim_inr, above]

def f_interleave (j c r : α) : L.Formula α :=
  fand (f_binary j) (fand (f_binary c) (fand (f_binary r) (every (fimp (f_nat (.inr ())) (someOne (someOne (fand (f_add (.inl (.inl (.inr ()))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (fand (f_succ (.inl (.inr ())) (.inr ())) (every (fand (fiff (f_app (.inl (.inl (.inl (.inl j)))) (.inl (.inl (.inr ()))) (.inr ())) (f_app (.inl (.inl (.inl (.inl c)))) (.inl (.inl (.inl (.inr ())))) (.inr ()))) (fiff (f_app (.inl (.inl (.inl (.inl j)))) (.inl (.inr ())) (.inr ())) (f_app (.inl (.inl (.inl (.inl r)))) (.inl (.inl (.inl (.inr ())))) (.inr ())))))))))))))

theorem realize_interleave (j c r : α) (valuation : α → M) :
    (f_interleave j c r).Realize valuation ↔ interleave (valuation j) (valuation c) (valuation r) := by
  simp only [f_interleave, fand, Formula.realize_inf, realize_binary, every_iff, fimp, Formula.realize_imp, realize_nat, someOne_iff, realize_add, realize_succ, fiff, Formula.realize_iff, realize_app, Sum.elim_inl, Sum.elim_inr, interleave]

def f_aboveJoin (d c r : α) : L.Formula α :=
  someOne (fand (f_interleave (.inr ()) (.inl c) (.inl r)) (f_above (.inl d) (.inr ())))

theorem realize_aboveJoin (d c r : α) (valuation : α → M) :
    (f_aboveJoin d c r).Realize valuation ↔ aboveJoin (valuation d) (valuation c) (valuation r) := by
  simp only [f_aboveJoin, someOne_iff, fand, Formula.realize_inf, realize_interleave, realize_above, Sum.elim_inl, Sum.elim_inr, aboveJoin]

def f_cantorSubset (A : α) : L.Formula α :=
  every (fimp (atom (.inr ()) (.inl A)) (f_binary (.inr ())))

theorem realize_cantorSubset (A : α) (valuation : α → M) :
    (f_cantorSubset A).Realize valuation ↔ cantorSubset (valuation A) := by
  simp only [f_cantorSubset, every_iff, fimp, Formula.realize_imp, atom_iff, realize_binary, Sum.elim_inl, Sum.elim_inr, cantorSubset]

def f_agrees (r x n : α) : L.Formula α :=
  every (fimp (atom (.inr ()) (.inl n)) (every (fiff (f_app (.inl (.inl r)) (.inl (.inr ())) (.inr ())) (f_app (.inl (.inl x)) (.inl (.inr ())) (.inr ())))))

theorem realize_agrees (r x n : α) (valuation : α → M) :
    (f_agrees r x n).Realize valuation ↔ agrees (valuation r) (valuation x) (valuation n) := by
  simp only [f_agrees, every_iff, fimp, Formula.realize_imp, atom_iff, fiff, Formula.realize_iff, realize_app, Sum.elim_inl, Sum.elim_inr, agrees]

def f_cylinder (A r n : α) : L.Formula α :=
  every (fiff (atom (.inr ()) (.inl A)) (fand (f_binary (.inr ())) (f_agrees (.inr ()) (.inl r) (.inl n))))

theorem realize_cylinder (A r n : α) (valuation : α → M) :
    (f_cylinder A r n).Realize valuation ↔ cylinder (valuation A) (valuation r) (valuation n) := by
  simp only [f_cylinder, every_iff, fiff, Formula.realize_iff, atom_iff, fand, Formula.realize_inf, realize_binary, realize_agrees, Sum.elim_inl, Sum.elim_inr, cylinder]

def f_sequenceIn (F D : α) : L.Formula α :=
  someOne (fand (f_omega (.inr ())) (f_graph (.inl F) (.inr ()) (.inl D)))

theorem realize_sequenceIn (F D : α) (valuation : α → M) :
    (f_sequenceIn F D).Realize valuation ↔ sequenceIn (valuation F) (valuation D) := by
  simp only [f_sequenceIn, someOne_iff, fand, Formula.realize_inf, realize_omega, realize_graph, Sum.elim_inl, Sum.elim_inr, sequenceIn]

def f_inUnion (F r : α) : L.Formula α :=
  someOne (someOne (fand (f_nat (.inl (.inr ()))) (fand (f_app (.inl (.inl F)) (.inl (.inr ())) (.inr ())) (atom (.inl (.inl r)) (.inr ())))))

theorem realize_inUnion (F r : α) (valuation : α → M) :
    (f_inUnion F r).Realize valuation ↔ inUnion (valuation F) (valuation r) := by
  simp only [f_inUnion, someOne_iff, fand, Formula.realize_inf, realize_nat, realize_app, atom_iff, Sum.elim_inl, Sum.elim_inr, inUnion]

def f_unionOf (F A : α) : L.Formula α :=
  every (fiff (atom (.inr ()) (.inl A)) (f_inUnion (.inl F) (.inr ())))

theorem realize_unionOf (F A : α) (valuation : α → M) :
    (f_unionOf F A).Realize valuation ↔ unionOf (valuation F) (valuation A) := by
  simp only [f_unionOf, every_iff, fiff, Formula.realize_iff, atom_iff, realize_inUnion, Sum.elim_inl, Sum.elim_inr, unionOf]

def f_cylinderSigma (D : α) : L.Formula α :=
  fand (every (fimp (atom (.inr ()) (.inl D)) (f_cantorSubset (.inr ())))) (fand (every (every (fimp (f_binary (.inl (.inr ()))) (fimp (f_nat (.inr ())) (someOne (fand (atom (.inr ()) (.inl (.inl (.inl D)))) (f_cylinder (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ()))))))))) (fand (every (fimp (atom (.inr ()) (.inl D)) (someOne (fand (atom (.inr ()) (.inl (.inl D))) (every (fiff (atom (.inr ()) (.inl (.inr ()))) (fand (f_binary (.inr ())) (fnot (atom (.inr ()) (.inl (.inl (.inr ())))))))))))) (every (fimp (f_sequenceIn (.inr ()) (.inl D)) (someOne (fand (atom (.inr ()) (.inl (.inl D))) (f_unionOf (.inl (.inr ())) (.inr ()))))))))

theorem realize_cylinderSigma (D : α) (valuation : α → M) :
    (f_cylinderSigma D).Realize valuation ↔ cylinderSigma (valuation D) := by
  simp only [f_cylinderSigma, fand, Formula.realize_inf, every_iff, fimp, Formula.realize_imp, atom_iff, realize_cantorSubset, realize_binary, realize_nat, someOne_iff, realize_cylinder, fiff, Formula.realize_iff, fnot, Formula.realize_not, realize_sequenceIn, realize_unionOf, Sum.elim_inl, Sum.elim_inr, cylinderSigma]

def f_borel (A : α) : L.Formula α :=
  fand (f_cantorSubset A) (every (fimp (f_cylinderSigma (.inr ())) (atom (.inl A) (.inr ()))))

theorem realize_borel (A : α) (valuation : α → M) :
    (f_borel A).Realize valuation ↔ borel (valuation A) := by
  simp only [f_borel, fand, Formula.realize_inf, realize_cantorSubset, every_iff, fimp, Formula.realize_imp, realize_cylinderSigma, atom_iff, Sum.elim_inl, Sum.elim_inr, borel]

def f_borelFamily (D : α) : L.Formula α :=
  fand (f_cylinderSigma D) (every (fiff (atom (.inr ()) (.inl D)) (f_borel (.inr ()))))

theorem realize_borelFamily (D : α) (valuation : α → M) :
    (f_borelFamily D).Realize valuation ↔ borelFamily (valuation D) := by
  simp only [f_borelFamily, fand, Formula.realize_inf, realize_cylinderSigma, every_iff, fiff, Formula.realize_iff, atom_iff, realize_borel, Sum.elim_inl, Sum.elim_inr, borelFamily]

def f_disjointSequence (F : α) : L.Formula α :=
  every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_nat (.inr ())) (fimp (fnot (same (.inl (.inr ())) (.inr ()))) (every (every (fimp (f_app (.inl (.inl (.inl (.inl F)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (fimp (f_app (.inl (.inl (.inl (.inl F)))) (.inl (.inl (.inr ()))) (.inr ())) (every (fimp (atom (.inr ()) (.inl (.inl (.inr ())))) (fnot (atom (.inr ()) (.inl (.inr ()))))))))))))))

theorem realize_disjointSequence (F : α) (valuation : α → M) :
    (f_disjointSequence F).Realize valuation ↔ disjointSequence (valuation F) := by
  simp only [f_disjointSequence, every_iff, fimp, Formula.realize_imp, realize_nat, fnot, Formula.realize_not, same_iff, realize_app, atom_iff, Sum.elim_inl, Sum.elim_inr, disjointSequence, ne_eq]

def f_nowhereDense (A : α) : L.Formula α :=
  fand (f_cantorSubset A) (every (every (fimp (f_binary (.inl (.inr ()))) (fimp (f_nat (.inr ())) (someOne (someOne (fand (f_binary (.inl (.inr ()))) (fand (f_nat (.inr ())) (fand (forr (same (.inr ()) (.inl (.inl (.inr ())))) (atom (.inl (.inl (.inr ()))) (.inr ()))) (fand (f_agrees (.inl (.inr ())) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (every (fimp (atom (.inr ()) (.inl (.inl (.inl (.inl (.inl A)))))) (fnot (f_agrees (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ()))))))))))))))))

theorem realize_nowhereDense (A : α) (valuation : α → M) :
    (f_nowhereDense A).Realize valuation ↔ nowhereDense (valuation A) := by
  simp only [f_nowhereDense, fand, Formula.realize_inf, realize_cantorSubset, every_iff, fimp, Formula.realize_imp, realize_binary, realize_nat, someOne_iff, forr, Formula.realize_sup, same_iff, atom_iff, realize_agrees, fnot, Formula.realize_not, Sum.elim_inl, Sum.elim_inr, nowhereDense]

def f_fraction (a b : α) : L.Formula α :=
  fand (f_nat a) (fand (f_nat b) (fnot (f_zero b)))

theorem realize_fraction (a b : α) (valuation : α → M) :
    (f_fraction a b).Realize valuation ↔ fraction (valuation a) (valuation b) := by
  simp only [f_fraction, fand, Formula.realize_inf, realize_nat, fnot, Formula.realize_not, realize_zero, fraction]

def f_ratioLT (a b c d : α) : L.Formula α :=
  someOne (someOne (fand (f_mul (.inl (.inl a)) (.inl (.inl d)) (.inl (.inr ()))) (fand (f_mul (.inl (.inl c)) (.inl (.inl b)) (.inr ())) (atom (.inl (.inr ())) (.inr ())))))

theorem realize_ratioLT (a b c d : α) (valuation : α → M) :
    (f_ratioLT a b c d).Realize valuation ↔ ratioLT (valuation a) (valuation b) (valuation c) (valuation d) := by
  simp only [f_ratioLT, someOne_iff, fand, Formula.realize_inf, realize_mul, atom_iff, Sum.elim_inl, Sum.elim_inr, ratioLT]

def f_unitCut (v : α) : L.Formula α :=
  fand (every (fimp (atom (.inr ()) (.inl v)) (someOne (someOne (fand (f_orderedPair (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (fand (f_fraction (.inl (.inr ())) (.inr ())) (atom (.inl (.inr ())) (.inr ())))))))) (every (every (fimp (f_fraction (.inl (.inr ())) (.inr ())) (fiff (f_app (.inl (.inl v)) (.inl (.inr ())) (.inr ())) (someOne (someOne (fand (f_fraction (.inl (.inr ())) (.inr ())) (fand (f_app (.inl (.inl (.inl (.inl v)))) (.inl (.inr ())) (.inr ())) (f_ratioLT (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ()))))))))))

theorem realize_unitCut (v : α) (valuation : α → M) :
    (f_unitCut v).Realize valuation ↔ unitCut (valuation v) := by
  simp only [f_unitCut, fand, Formula.realize_inf, every_iff, fimp, Formula.realize_imp, atom_iff, someOne_iff, realize_orderedPair, realize_fraction, fiff, Formula.realize_iff, realize_app, realize_ratioLT, Sum.elim_inl, Sum.elim_inr, unitCut]

def f_rationalValue (v a b : α) : L.Formula α :=
  fand (f_unitCut v) (fand (f_fraction a b) (every (every (fimp (f_fraction (.inl (.inr ())) (.inr ())) (fiff (f_app (.inl (.inl v)) (.inl (.inr ())) (.inr ())) (f_ratioLT (.inl (.inr ())) (.inr ()) (.inl (.inl a)) (.inl (.inl b))))))))

theorem realize_rationalValue (v a b : α) (valuation : α → M) :
    (f_rationalValue v a b).Realize valuation ↔ rationalValue (valuation v) (valuation a) (valuation b) := by
  simp only [f_rationalValue, fand, Formula.realize_inf, realize_unitCut, realize_fraction, every_iff, fimp, Formula.realize_imp, fiff, Formula.realize_iff, realize_app, realize_ratioLT, Sum.elim_inl, Sum.elim_inr, rationalValue]

def f_sumCut (v w z : α) : L.Formula α :=
  every (every (fimp (f_fraction (.inl (.inr ())) (.inr ())) (fiff (f_app (.inl (.inl z)) (.inl (.inr ())) (.inr ())) (someOne (someOne (someOne (someOne (fand (f_fraction (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (fand (f_fraction (.inl (.inl (.inr ()))) (.inl (.inr ()))) (fand (forr (f_zero (.inl (.inl (.inl (.inr ()))))) (f_app (.inl (.inl (.inl (.inl (.inl (.inl v)))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())))) (fand (forr (f_zero (.inl (.inl (.inr ())))) (f_app (.inl (.inl (.inl (.inl (.inl (.inl w)))))) (.inl (.inl (.inr ()))) (.inl (.inr ())))) (fand (f_add (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inr ())) (f_ratioLT (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inr ()) (.inl (.inr ())))))))))))))))

theorem realize_sumCut (v w z : α) (valuation : α → M) :
    (f_sumCut v w z).Realize valuation ↔ sumCut (valuation v) (valuation w) (valuation z) := by
  simp only [f_sumCut, every_iff, fimp, Formula.realize_imp, realize_fraction, fiff, Formula.realize_iff, realize_app, someOne_iff, fand, Formula.realize_inf, forr, Formula.realize_sup, realize_zero, realize_add, realize_ratioLT, Sum.elim_inl, Sum.elim_inr, sumCut]

def f_partialSums (μ F S : α) : L.Formula α :=
  fand (someOne (f_sequenceIn (.inl S) (.inr ()))) (fand (every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_app (.inl (.inl S)) (.inl (.inr ())) (.inr ())) (f_unitCut (.inr ())))))) (fand (someOne (fand (f_zero (.inr ())) (f_app (.inl S) (.inr ()) (.inr ())))) (every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_succ (.inl (.inr ())) (.inr ())) (someOne (someOne (someOne (someOne (fand (f_app (.inl (.inl (.inl (.inl (.inl (.inl F)))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inr ()))))) (fand (f_app (.inl (.inl (.inl (.inl (.inl (.inl μ)))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (fand (f_app (.inl (.inl (.inl (.inl (.inl (.inl S)))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inr ()))) (fand (f_app (.inl (.inl (.inl (.inl (.inl (.inl S)))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inr ())) (f_sumCut (.inl (.inr ())) (.inl (.inl (.inr ()))) (.inr ()))))))))))))))))

theorem realize_partialSums (μ F S : α) (valuation : α → M) :
    (f_partialSums μ F S).Realize valuation ↔ partialSums (valuation μ) (valuation F) (valuation S) := by
  simp only [f_partialSums, fand, Formula.realize_inf, someOne_iff, realize_sequenceIn, every_iff, fimp, Formula.realize_imp, realize_nat, realize_app, realize_unitCut, realize_zero, realize_succ, realize_sumCut, Sum.elim_inl, Sum.elim_inr, partialSums]

def f_countablyAdditive (μ D : α) : L.Formula α :=
  every (fimp (f_sequenceIn (.inr ()) (.inl D)) (fimp (f_disjointSequence (.inr ())) (someOne (someOne (someOne (fand (f_unionOf (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (fand (f_app (.inl (.inl (.inl (.inl μ)))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (fand (f_partialSums (.inl (.inl (.inl (.inl μ)))) (.inl (.inl (.inl (.inr ())))) (.inr ())) (every (every (fimp (f_fraction (.inl (.inr ())) (.inr ())) (fiff (f_app (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ())) (someOne (someOne (fand (f_nat (.inl (.inr ()))) (fand (f_app (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inr ())) (.inr ())) (f_app (.inr ()) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))))))))))))))))))))

theorem realize_countablyAdditive (μ D : α) (valuation : α → M) :
    (f_countablyAdditive μ D).Realize valuation ↔ countablyAdditive (valuation μ) (valuation D) := by
  simp only [f_countablyAdditive, every_iff, fimp, Formula.realize_imp, realize_sequenceIn, realize_disjointSequence, someOne_iff, fand, Formula.realize_inf, realize_unionOf, realize_app, realize_partialSums, realize_fraction, fiff, Formula.realize_iff, realize_nat, Sum.elim_inl, Sum.elim_inr, countablyAdditive]

def f_normalized (μ : α) : L.Formula α :=
  someOne (someOne (someOne (someOne (fand (every (fiff (atom (.inr ()) (.inl (.inl (.inl (.inl (.inr ())))))) (f_binary (.inr ())))) (fand (f_app (.inl (.inl (.inl (.inl μ)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (fand (f_zero (.inl (.inr ()))) (fand (f_succ (.inl (.inr ())) (.inr ())) (fand (f_rationalValue (.inl (.inl (.inr ()))) (.inr ()) (.inr ())) (f_app (.inl (.inl (.inl (.inl μ)))) (.inl (.inr ())) (.inl (.inr ())))))))))))

theorem realize_normalized (μ : α) (valuation : α → M) :
    (f_normalized μ).Realize valuation ↔ normalized (valuation μ) := by
  simp only [f_normalized, someOne_iff, fand, Formula.realize_inf, every_iff, fiff, Formula.realize_iff, atom_iff, realize_binary, realize_app, realize_zero, realize_succ, realize_rationalValue, Sum.elim_inl, Sum.elim_inr, normalized]

def f_twoPower (n k : α) : L.Formula α :=
  fand (f_nat n) (fand (f_nat k) (someOne (someOne (someOne (someOne (someOne (fand (f_succ (.inl (.inl (.inl (.inl (.inl n))))) (.inl (.inl (.inl (.inl (.inr ())))))) (fand (f_graph (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inr ())))) (fand (f_zero (.inl (.inr ()))) (fand (f_succ (.inl (.inr ())) (.inr ())) (fand (f_app (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ())) (fand (f_app (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inl (.inl n))))) (.inl (.inl (.inl (.inl (.inl k)))))) (every (fimp (atom (.inr ()) (.inl (.inl (.inl (.inl (.inl (.inl n))))))) (someOne (someOne (someOne (fand (f_succ (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (fand (f_app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (fand (f_app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr ())))))))) (.inl (.inl (.inr ()))) (.inr ())) (f_add (.inl (.inr ())) (.inl (.inr ())) (.inr ()))))))))))))))))))))))

theorem realize_twoPower (n k : α) (valuation : α → M) :
    (f_twoPower n k).Realize valuation ↔ twoPower (valuation n) (valuation k) := by
  simp only [f_twoPower, fand, Formula.realize_inf, realize_nat, someOne_iff, realize_succ, realize_graph, realize_zero, realize_app, every_iff, fimp, Formula.realize_imp, atom_iff, realize_add, Sum.elim_inl, Sum.elim_inr, twoPower]

def f_borelProbability (μ : α) : L.Formula α :=
  someOne (someOne (fand (f_borelFamily (.inl (.inr ()))) (fand (f_graph (.inl (.inl μ)) (.inl (.inr ())) (.inr ())) (fand (every (every (fimp (atom (.inl (.inr ())) (.inl (.inl (.inl (.inr ()))))) (fimp (f_app (.inl (.inl (.inl (.inl μ)))) (.inl (.inr ())) (.inr ())) (f_unitCut (.inr ())))))) (fand (f_normalized (.inl (.inl μ))) (f_countablyAdditive (.inl (.inl μ)) (.inl (.inr ()))))))))

theorem realize_borelProbability (μ : α) (valuation : α → M) :
    (f_borelProbability μ).Realize valuation ↔ borelProbability (valuation μ) := by
  simp only [f_borelProbability, someOne_iff, fand, Formula.realize_inf, realize_borelFamily, realize_graph, every_iff, fimp, Formula.realize_imp, atom_iff, realize_app, realize_unitCut, realize_normalized, realize_countablyAdditive, Sum.elim_inl, Sum.elim_inr, borelProbability]

def f_fairCoin (μ : α) : L.Formula α :=
  fand (f_borelProbability μ) (every (every (fimp (f_binary (.inl (.inr ()))) (fimp (f_nat (.inr ())) (someOne (someOne (someOne (someOne (someOne (fand (f_cylinder (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (fand (f_app (.inl (.inl (.inl (.inl (.inl (.inl (.inl μ))))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (fand (f_zero (.inl (.inl (.inr ())))) (fand (f_succ (.inl (.inl (.inr ()))) (.inl (.inr ()))) (fand (f_twoPower (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inr ())) (f_rationalValue (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ()))))))))))))))))

theorem realize_fairCoin (μ : α) (valuation : α → M) :
    (f_fairCoin μ).Realize valuation ↔ fairCoin (valuation μ) := by
  simp only [f_fairCoin, fand, Formula.realize_inf, realize_borelProbability, every_iff, fimp, Formula.realize_imp, realize_binary, realize_nat, someOne_iff, realize_cylinder, realize_app, realize_zero, realize_succ, realize_twoPower, realize_rationalValue, Sum.elim_inl, Sum.elim_inr, fairCoin]

def f_conull (μ E : α) : L.Formula α :=
  fand (f_cantorSubset E) (someOne (someOne (fand (f_borel (.inl (.inr ()))) (fand (f_zero (.inr ())) (fand (f_app (.inl (.inl μ)) (.inl (.inr ())) (.inr ())) (every (fimp (f_binary (.inr ())) (fimp (fnot (atom (.inr ()) (.inl (.inl (.inl E))))) (atom (.inr ()) (.inl (.inl (.inr ()))))))))))))

theorem realize_conull (μ E : α) (valuation : α → M) :
    (f_conull μ E).Realize valuation ↔ conull (valuation μ) (valuation E) := by
  simp only [f_conull, fand, Formula.realize_inf, realize_cantorSubset, someOne_iff, realize_borel, realize_zero, realize_app, every_iff, fimp, Formula.realize_imp, realize_binary, fnot, Formula.realize_not, atom_iff, Sum.elim_inl, Sum.elim_inr, conull]

def f_comeager (E : α) : L.Formula α :=
  fand (f_cantorSubset E) (someOne (someOne (fand (f_sequenceIn (.inl (.inr ())) (.inr ())) (fand (every (every (fimp (f_nat (.inl (.inr ()))) (fimp (f_app (.inl (.inl (.inl (.inr ())))) (.inl (.inr ())) (.inr ())) (f_nowhereDense (.inr ())))))) (every (fimp (f_binary (.inr ())) (fimp (fnot (atom (.inr ()) (.inl (.inl (.inl E))))) (f_inUnion (.inl (.inl (.inr ()))) (.inr ())))))))))

theorem realize_comeager (E : α) (valuation : α → M) :
    (f_comeager E).Realize valuation ↔ comeager (valuation E) := by
  simp only [f_comeager, fand, Formula.realize_inf, realize_cantorSubset, someOne_iff, realize_sequenceIn, every_iff, fimp, Formula.realize_imp, realize_nat, realize_app, realize_nowhereDense, realize_binary, fnot, Formula.realize_not, atom_iff, realize_inUnion, Sum.elim_inl, Sum.elim_inr, comeager]

def f_openCantor (A : α) : L.Formula α :=
  fand (f_cantorSubset A) (every (fimp (atom (.inr ()) (.inl A)) (someOne (fand (f_nat (.inr ())) (every (fimp (f_binary (.inr ())) (fimp (f_agrees (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (atom (.inr ()) (.inl (.inl (.inl A)))))))))))

theorem realize_openCantor (A : α) (valuation : α → M) :
    (f_openCantor A).Realize valuation ↔ openCantor (valuation A) := by
  simp only [f_openCantor, fand, Formula.realize_inf, realize_cantorSubset, every_iff, fimp, Formula.realize_imp, atom_iff, someOne_iff, realize_nat, realize_binary, realize_agrees, Sum.elim_inl, Sum.elim_inr, openCantor]

def f_closedCantor (A : α) : L.Formula α :=
  fand (f_cantorSubset A) (every (fimp (f_binary (.inr ())) (fimp (fnot (atom (.inr ()) (.inl A))) (someOne (fand (f_nat (.inr ())) (every (fimp (f_binary (.inr ())) (fimp (f_agrees (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (fnot (atom (.inr ()) (.inl (.inl (.inl A)))))))))))))

theorem realize_closedCantor (A : α) (valuation : α → M) :
    (f_closedCantor A).Realize valuation ↔ closedCantor (valuation A) := by
  simp only [f_closedCantor, fand, Formula.realize_inf, realize_cantorSubset, every_iff, fimp, Formula.realize_imp, realize_binary, fnot, Formula.realize_not, atom_iff, someOne_iff, realize_nat, realize_agrees, Sum.elim_inl, Sum.elim_inr, closedCantor]

def f_denseOpen (U : α) : L.Formula α :=
  fand (f_openCantor U) (every (every (fimp (f_binary (.inl (.inr ()))) (fimp (f_nat (.inr ())) (someOne (someOne (fand (f_binary (.inl (.inr ()))) (fand (f_nat (.inr ())) (fand (forr (same (.inr ()) (.inl (.inl (.inr ())))) (atom (.inl (.inl (.inr ()))) (.inr ()))) (fand (f_agrees (.inl (.inr ())) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (every (fimp (f_binary (.inr ())) (fimp (f_agrees (.inr ()) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (atom (.inr ()) (.inl (.inl (.inl (.inl (.inl U)))))))))))))))))))

theorem realize_denseOpen (U : α) (valuation : α → M) :
    (f_denseOpen U).Realize valuation ↔ denseOpen (valuation U) := by
  simp only [f_denseOpen, fand, Formula.realize_inf, realize_openCantor, every_iff, fimp, Formula.realize_imp, realize_binary, realize_nat, someOne_iff, forr, Formula.realize_sup, same_iff, atom_iff, realize_agrees, Sum.elim_inl, Sum.elim_inr, denseOpen]

def f_history (h n : α) : L.Formula α :=
  someOne (fand (f_omega (.inr ())) (fand (atom (.inl n) (.inr ())) (f_graph (.inl h) (.inl n) (.inr ()))))

theorem realize_history (h n : α) (valuation : α → M) :
    (f_history h n).Realize valuation ↔ history (valuation h) (valuation n) := by
  simp only [f_history, someOne_iff, fand, Formula.realize_inf, realize_omega, atom_iff, realize_graph, Sum.elim_inl, Sum.elim_inr, history]

def f_strategy (s : α) : L.Formula α :=
  someOne (someOne (fand (f_omega (.inl (.inr ()))) (fand (every (fiff (atom (.inr ()) (.inl (.inr ()))) (someOne (f_history (.inl (.inr ())) (.inr ()))))) (f_graph (.inl (.inl s)) (.inr ()) (.inl (.inr ()))))))

theorem realize_strategy (s : α) (valuation : α → M) :
    (f_strategy s).Realize valuation ↔ strategy (valuation s) := by
  simp only [f_strategy, someOne_iff, fand, Formula.realize_inf, realize_omega, every_iff, fiff, Formula.realize_iff, atom_iff, realize_history, realize_graph, Sum.elim_inl, Sum.elim_inr, strategy]

def f_prefixOf (z h n : α) : L.Formula α :=
  fand (f_history h n) (every (fimp (atom (.inr ()) (.inl n)) (every (fiff (f_app (.inl (.inl h)) (.inl (.inr ())) (.inr ())) (f_app (.inl (.inl z)) (.inl (.inr ())) (.inr ()))))))

theorem realize_prefixOf (z h n : α) (valuation : α → M) :
    (f_prefixOf z h n).Realize valuation ↔ prefixOf (valuation z) (valuation h) (valuation n) := by
  simp only [f_prefixOf, fand, Formula.realize_inf, realize_history, every_iff, fimp, Formula.realize_imp, atom_iff, fiff, Formula.realize_iff, realize_app, Sum.elim_inl, Sum.elim_inr, prefixOf]

def f_followsI (z s : α) : L.Formula α :=
  every (fimp (f_nat (.inr ())) (someOne (someOne (someOne (fand (f_add (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (fand (f_prefixOf (.inl (.inl (.inl (.inl z)))) (.inl (.inr ())) (.inl (.inl (.inr ())))) (fand (f_app (.inl (.inl (.inl (.inl s)))) (.inl (.inr ())) (.inr ())) (f_app (.inl (.inl (.inl (.inl z)))) (.inl (.inl (.inr ()))) (.inr ())))))))))

theorem realize_followsI (z s : α) (valuation : α → M) :
    (f_followsI z s).Realize valuation ↔ followsI (valuation z) (valuation s) := by
  simp only [f_followsI, every_iff, fimp, Formula.realize_imp, realize_nat, someOne_iff, fand, Formula.realize_inf, realize_add, realize_prefixOf, realize_app, Sum.elim_inl, Sum.elim_inr, followsI]

def f_followsII (z s : α) : L.Formula α :=
  every (fimp (f_nat (.inr ())) (someOne (someOne (someOne (someOne (fand (f_add (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (fand (f_succ (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (fand (f_prefixOf (.inl (.inl (.inl (.inl (.inl z))))) (.inl (.inr ())) (.inl (.inl (.inr ())))) (fand (f_app (.inl (.inl (.inl (.inl (.inl s))))) (.inl (.inr ())) (.inr ())) (f_app (.inl (.inl (.inl (.inl (.inl z))))) (.inl (.inl (.inr ()))) (.inr ())))))))))))

theorem realize_followsII (z s : α) (valuation : α → M) :
    (f_followsII z s).Realize valuation ↔ followsII (valuation z) (valuation s) := by
  simp only [f_followsII, every_iff, fimp, Formula.realize_imp, realize_nat, someOne_iff, fand, Formula.realize_inf, realize_add, realize_succ, realize_prefixOf, realize_app, Sum.elim_inl, Sum.elim_inr, followsII]

def f_row (A r d : α) : L.Formula α :=
  someOne (fand (f_orderedPair (.inr ()) (.inl r) (.inl d)) (atom (.inr ()) (.inl A)))

theorem realize_row (A r d : α) (valuation : α → M) :
    (f_row A r d).Realize valuation ↔ row (valuation A) (valuation r) (valuation d) := by
  simp only [f_row, someOne_iff, fand, Formula.realize_inf, realize_orderedPair, atom_iff, Sum.elim_inl, Sum.elim_inr, row]

def f_coneRow (A r : α) : L.Formula α :=
  someOne (fand (f_binary (.inr ())) (every (fimp (f_degree (.inr ())) (fimp (f_above (.inr ()) (.inl (.inr ()))) (f_row (.inl (.inl A)) (.inl (.inl r)) (.inr ()))))))

theorem realize_coneRow (A r : α) (valuation : α → M) :
    (f_coneRow A r).Realize valuation ↔ coneRow (valuation A) (valuation r) := by
  simp only [f_coneRow, someOne_iff, fand, Formula.realize_inf, realize_binary, every_iff, fimp, Formula.realize_imp, realize_degree, realize_above, realize_row, Sum.elim_inl, Sum.elim_inr, coneRow]

def f_coneTest (A H : α) : L.Formula α :=
  every (fiff (atom (.inr ()) (.inl H)) (fand (f_binary (.inr ())) (f_coneRow (.inl A) (.inr ()))))

theorem realize_coneTest (A H : α) (valuation : α → M) :
    (f_coneTest A H).Realize valuation ↔ coneTest (valuation A) (valuation H) := by
  simp only [f_coneTest, every_iff, fiff, Formula.realize_iff, atom_iff, fand, Formula.realize_inf, realize_binary, realize_coneRow, Sum.elim_inl, Sum.elim_inr, coneTest]

def f_good (A H c r : α) : L.Formula α :=
  every (fimp (f_degree (.inr ())) (fimp (f_aboveJoin (.inr ()) (.inl c) (.inl r)) (fiff (f_row (.inl A) (.inl r) (.inr ())) (atom (.inl r) (.inl H)))))

theorem realize_good (A H c r : α) (valuation : α → M) :
    (f_good A H c r).Realize valuation ↔ good (valuation A) (valuation H) (valuation c) (valuation r) := by
  simp only [f_good, every_iff, fimp, Formula.realize_imp, realize_degree, realize_aboveJoin, fiff, Formula.realize_iff, realize_row, atom_iff, Sum.elim_inl, Sum.elim_inr, good]

def f_goodDomain (A H c E : α) : L.Formula α :=
  every (fiff (atom (.inr ()) (.inl E)) (fand (f_binary (.inr ())) (f_good (.inl A) (.inl H) (.inl c) (.inr ()))))

theorem realize_goodDomain (A H c E : α) (valuation : α → M) :
    (f_goodDomain A H c E).Realize valuation ↔ goodDomain (valuation A) (valuation H) (valuation c) (valuation E) := by
  simp only [f_goodDomain, every_iff, fiff, Formula.realize_iff, atom_iff, fand, Formula.realize_inf, realize_binary, realize_good, Sum.elim_inl, Sum.elim_inr, goodDomain]

def f_bitRead (z i b : α) : L.Formula α :=
  fand (f_nat i) (fand (f_bit b) (someOne (fand (f_app (.inl z) (.inl i) (.inr ())) (fiff (f_zero (.inl b)) (f_zero (.inr ()))))))

theorem realize_bitRead (z i b : α) (valuation : α → M) :
    (f_bitRead z i b).Realize valuation ↔ bitRead (valuation z) (valuation i) (valuation b) := by
  simp only [f_bitRead, fand, Formula.realize_inf, realize_nat, realize_bit, someOne_iff, realize_app, fiff, Formula.realize_iff, realize_zero, Sum.elim_inl, Sum.elim_inr, bitRead]

def f_decode (z x : α) : L.Formula α :=
  fand (f_binary x) (every (every (fiff (f_app (.inl (.inl x)) (.inl (.inr ())) (.inr ())) (f_bitRead (.inl (.inl z)) (.inl (.inr ())) (.inr ())))))

theorem realize_decode (z x : α) (valuation : α → M) :
    (f_decode z x).Realize valuation ↔ decode (valuation z) (valuation x) := by
  simp only [f_decode, fand, Formula.realize_inf, realize_binary, every_iff, fiff, Formula.realize_iff, realize_app, realize_bitRead, Sum.elim_inl, Sum.elim_inr, decode]

def f_sectionWin (A r z : α) : L.Formula α :=
  someOne (someOne (fand (f_decode (.inl (.inl z)) (.inl (.inr ()))) (fand (f_degreeOf (.inr ()) (.inl (.inr ()))) (f_row (.inl (.inl A)) (.inl (.inl r)) (.inr ())))))

theorem realize_sectionWin (A r z : α) (valuation : α → M) :
    (f_sectionWin A r z).Realize valuation ↔ sectionWin (valuation A) (valuation r) (valuation z) := by
  simp only [f_sectionWin, someOne_iff, fand, Formula.realize_inf, realize_decode, realize_degreeOf, realize_row, Sum.elim_inl, Sum.elim_inr, sectionWin]

def f_winsI (A r s : α) : L.Formula α :=
  every (fimp (f_baire (.inr ())) (fimp (f_followsI (.inr ()) (.inl s)) (f_sectionWin (.inl A) (.inl r) (.inr ()))))

theorem realize_winsI (A r s : α) (valuation : α → M) :
    (f_winsI A r s).Realize valuation ↔ winsI (valuation A) (valuation r) (valuation s) := by
  simp only [f_winsI, every_iff, fimp, Formula.realize_imp, realize_baire, realize_followsI, realize_sectionWin, Sum.elim_inl, Sum.elim_inr, winsI]

def f_winsII (A r s : α) : L.Formula α :=
  every (fimp (f_baire (.inr ())) (fimp (f_followsII (.inr ()) (.inl s)) (fnot (f_sectionWin (.inl A) (.inl r) (.inr ())))))

theorem realize_winsII (A r s : α) (valuation : α → M) :
    (f_winsII A r s).Realize valuation ↔ winsII (valuation A) (valuation r) (valuation s) := by
  simp only [f_winsII, every_iff, fimp, Formula.realize_imp, realize_baire, realize_followsII, fnot, Formula.realize_not, realize_sectionWin, Sum.elim_inl, Sum.elim_inr, winsII]

def f_winner (A r s : α) : L.Formula α :=
  fand (f_strategy s) (forr (f_winsI A r s) (f_winsII A r s))

theorem realize_winner (A r s : α) (valuation : α → M) :
    (f_winner A r s).Realize valuation ↔ winner (valuation A) (valuation r) (valuation s) := by
  simp only [f_winner, fand, Formula.realize_inf, realize_strategy, forr, Formula.realize_sup, realize_winsI, realize_winsII, winner]

end IU822Internal.Form

