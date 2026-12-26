import IU892MSyntax

/-! Explicit syntax of the model-independent statement and its realization. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
open FirstOrder Language
namespace IU.SmallTests.Code
noncomputable section
variable {M : Type*} [L.Structure M] {α : Type}

def fSub (a b : α) : L.Formula α :=
  (universal (implies (atom (Sum.inr ()) (Sum.inl a)) (atom (Sum.inr ()) (Sum.inl b))))

theorem fSub_read (a b : α) (v : α → M) :
    (fSub a b).Realize v ↔ IU.SmallTests.Sub (v a) (v b) := by
  simp only [fSub, IU.SmallTests.Sub, atom_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fEmptySet (a : α) : L.Formula α :=
  (universal (neg (atom (Sum.inr ()) (Sum.inl a))))

theorem fEmptySet_read (a : α) (v : α → M) :
    (fEmptySet a).Realize v ↔ IU.SmallTests.EmptySet (v a) := by
  simp only [fEmptySet, IU.SmallTests.EmptySet, atom_read, neg_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fSingleton (s a : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl s)) (equal (Sum.inr ()) (Sum.inl a))))

theorem fSingleton_read (s a : α) (v : α → M) :
    (fSingleton s a).Realize v ↔ IU.SmallTests.Singleton (v s) (v a) := by
  simp only [fSingleton, IU.SmallTests.Singleton, atom_read, equal_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fDouble (s a b : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl s)) (either (equal (Sum.inr ()) (Sum.inl a)) (equal (Sum.inr ()) (Sum.inl b)))))

theorem fDouble_read (s a b : α) (v : α → M) :
    (fDouble s a b).Realize v ↔ IU.SmallTests.Double (v s) (v a) (v b) := by
  simp only [fDouble, IU.SmallTests.Double, atom_read, equal_read, either_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fSucc (s a : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl s)) (either (atom (Sum.inr ()) (Sum.inl a)) (equal (Sum.inr ()) (Sum.inl a)))))

theorem fSucc_read (s a : α) (v : α → M) :
    (fSucc s a).Realize v ↔ IU.SmallTests.Succ (v s) (v a) := by
  simp only [fSucc, IU.SmallTests.Succ, atom_read, equal_read, either_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fInductiveSet (a : α) : L.Formula α :=
  (both (existential (both (fEmptySet (Sum.inr ())) (atom (Sum.inr ()) (Sum.inl a)))) (universal (universal (implies (atom (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl a))) (implies (fSucc (Sum.inr ()) (Sum.inl (Sum.inr ()))) (atom (Sum.inr ()) (Sum.inl (Sum.inl a))))))))

theorem fInductiveSet_read (a : α) (v : α → M) :
    (fInductiveSet a).Realize v ↔ IU.SmallTests.InductiveSet (v a) := by
  simp only [fInductiveSet, IU.SmallTests.InductiveSet, fEmptySet_read, atom_read, both_read, existential_read, fSucc_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fOmega (w : α) : L.Formula α :=
  (both (fInductiveSet w) (universal (implies (fInductiveSet (Sum.inr ())) (fSub (Sum.inl w) (Sum.inr ())))))

theorem fOmega_read (w : α) (v : α → M) :
    (fOmega w).Realize v ↔ IU.SmallTests.Omega (v w) := by
  simp only [fOmega, IU.SmallTests.Omega, fInductiveSet_read, fSub_read, implies_read, universal_read, both_read, Sum.elim_inl, Sum.elim_inr]

def fBinary (b : α) : L.Formula α :=
  (existential (existential (both (fEmptySet (Sum.inl (Sum.inr ()))) (both (fSucc (Sum.inr ()) (Sum.inl (Sum.inr ()))) (fSucc (Sum.inl (Sum.inl b)) (Sum.inr ()))))))

theorem fBinary_read (b : α) (v : α → M) :
    (fBinary b).Realize v ↔ IU.SmallTests.Binary (v b) := by
  simp only [fBinary, IU.SmallTests.Binary, fEmptySet_read, fSucc_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fOP (p x y : α) : L.Formula α :=
  (existential (existential (both (fSingleton (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl x))) (both (fDouble (Sum.inr ()) (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y))) (fDouble (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inr ())) (Sum.inr ()))))))

theorem fOP_read (p x y : α) (v : α → M) :
    (fOP p x y).Realize v ↔ IU.SmallTests.OP (v p) (v x) (v y) := by
  simp only [fOP, IU.SmallTests.OP, fSingleton_read, fDouble_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fGet (f x y : α) : L.Formula α :=
  (existential (both (fOP (Sum.inr ()) (Sum.inl x) (Sum.inl y)) (atom (Sum.inr ()) (Sum.inl f))))

theorem fGet_read (f x y : α) (v : α → M) :
    (fGet f x y).Realize v ↔ IU.SmallTests.Get (v f) (v x) (v y) := by
  simp only [fGet, IU.SmallTests.Get, fOP_read, atom_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fSingleVal (f : α) : L.Formula α :=
  (universal (universal (universal (implies (fGet (Sum.inl (Sum.inl (Sum.inl f))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ()))) (implies (fGet (Sum.inl (Sum.inl (Sum.inl f))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())) (equal (Sum.inl (Sum.inr ())) (Sum.inr ())))))))

theorem fSingleVal_read (f : α) (v : α → M) :
    (fSingleVal f).Realize v ↔ IU.SmallTests.SingleVal (v f) := by
  simp only [fSingleVal, IU.SmallTests.SingleVal, fGet_read, equal_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fGraph (f a : α) : L.Formula α :=
  (both (universal (implies (atom (Sum.inr ()) (Sum.inl f)) (existential (existential (both (atom (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl a)))) (fOP (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ()))))))) (both (universal (implies (atom (Sum.inr ()) (Sum.inl a)) (existential (fGet (Sum.inl (Sum.inl f)) (Sum.inl (Sum.inr ())) (Sum.inr ()))))) (fSingleVal f)))

theorem fGraph_read (f a : α) (v : α → M) :
    (fGraph f a).Realize v ↔ IU.SmallTests.Graph (v f) (v a) := by
  simp only [fGraph, IU.SmallTests.Graph, atom_read, fOP_read, both_read, existential_read, implies_read, universal_read, fGet_read, fSingleVal_read, Sum.elim_inl, Sum.elim_inr]

def fMapTo (f a b : α) : L.Formula α :=
  (both (fGraph f a) (universal (universal (implies (fGet (Sum.inl (Sum.inl f)) (Sum.inl (Sum.inr ())) (Sum.inr ())) (atom (Sum.inr ()) (Sum.inl (Sum.inl b)))))))

theorem fMapTo_read (f a b : α) (v : α → M) :
    (fMapTo f a b).Realize v ↔ IU.SmallTests.MapTo (v f) (v a) (v b) := by
  simp only [fMapTo, IU.SmallTests.MapTo, fGraph_read, fGet_read, atom_read, implies_read, universal_read, both_read, Sum.elim_inl, Sum.elim_inr]

def fProductOf (d a b : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl d)) (existential (existential (both (atom (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl a)))) (both (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl b)))) (fOP (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ()))))))))

theorem fProductOf_read (d a b : α) (v : α → M) :
    (fProductOf d a b).Realize v ↔ IU.SmallTests.ProductOf (v d) (v a) (v b) := by
  simp only [fProductOf, IU.SmallTests.ProductOf, atom_read, fOP_read, both_read, existential_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fPowerOf (t n c : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl t)) (fMapTo (Sum.inr ()) (Sum.inl n) (Sum.inl c))))

theorem fPowerOf_read (t n c : α) (v : α → M) :
    (fPowerOf t n c).Realize v ↔ IU.SmallTests.PowerOf (v t) (v n) (v c) := by
  simp only [fPowerOf, IU.SmallTests.PowerOf, atom_read, fMapTo_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fCantorSpace (c w : α) : L.Formula α :=
  (existential (both (fBinary (Sum.inr ())) (fPowerOf (Sum.inl c) (Sum.inl w) (Sum.inr ()))))

theorem fCantorSpace_read (c w : α) (v : α → M) :
    (fCantorSpace c w).Realize v ↔ IU.SmallTests.CantorSpace (v c) (v w) := by
  simp only [fCantorSpace, IU.SmallTests.CantorSpace, fBinary_read, fPowerOf_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fInjectiveOn (f : α) : L.Formula α :=
  (universal (universal (universal (implies (fGet (Sum.inl (Sum.inl (Sum.inl f))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())) (implies (fGet (Sum.inl (Sum.inl (Sum.inl f))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (equal (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ()))))))))

theorem fInjectiveOn_read (f : α) (v : α → M) :
    (fInjectiveOn f).Realize v ↔ IU.SmallTests.InjectiveOn (v f) := by
  simp only [fInjectiveOn, IU.SmallTests.InjectiveOn, fGet_read, equal_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fCountableIn (a w : α) : L.Formula α :=
  (existential (both (fMapTo (Sum.inr ()) (Sum.inl a) (Sum.inl w)) (fInjectiveOn (Sum.inr ()))))

theorem fCountableIn_read (a w : α) (v : α → M) :
    (fCountableIn a w).Realize v ↔ IU.SmallTests.CountableIn (v a) (v w) := by
  simp only [fCountableIn, IU.SmallTests.CountableIn, fMapTo_read, fInjectiveOn_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fPrefixOf (f x n : α) : L.Formula α :=
  (both (fGraph f n) (fSub f x))

theorem fPrefixOf_read (f x n : α) (v : α → M) :
    (fPrefixOf f x n).Realize v ↔ IU.SmallTests.PrefixOf (v f) (v x) (v n) := by
  simp only [fPrefixOf, IU.SmallTests.PrefixOf, fGraph_read, fSub_read, both_read]

def fWord (s w : α) : L.Formula α :=
  (existential (existential (both (fBinary (Sum.inl (Sum.inr ()))) (both (atom (Sum.inr ()) (Sum.inl (Sum.inl w))) (fMapTo (Sum.inl (Sum.inl s)) (Sum.inr ()) (Sum.inl (Sum.inr ())))))))

theorem fWord_read (s w : α) (v : α → M) :
    (fWord s w).Realize v ↔ IU.SmallTests.Word (v s) (v w) := by
  simp only [fWord, IU.SmallTests.Word, fBinary_read, atom_read, fMapTo_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fHasBoth (f x y z : α) : L.Formula α :=
  (existential (both (fOP (Sum.inr ()) (Sum.inl x) (Sum.inl y)) (fGet (Sum.inl f) (Sum.inr ()) (Sum.inl z))))

theorem fHasBoth_read (f x y z : α) (v : α → M) :
    (fHasBoth f x y z).Realize v ↔ IU.SmallTests.HasBoth (v f) (v x) (v y) (v z) := by
  simp only [fHasBoth, IU.SmallTests.HasBoth, fOP_read, fGet_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fSameAt (f g i : α) : L.Formula α :=
  (universal (universal (implies (fGet (Sum.inl (Sum.inl f)) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr ()))) (implies (fGet (Sum.inl (Sum.inl g)) (Sum.inl (Sum.inl i)) (Sum.inr ())) (equal (Sum.inl (Sum.inr ())) (Sum.inr ()))))))

theorem fSameAt_read (f g i : α) (v : α → M) :
    (fSameAt f g i).Realize v ↔ IU.SmallTests.SameAt (v f) (v g) (v i) := by
  simp only [fSameAt, IU.SmallTests.SameAt, fGet_read, equal_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fAgreeBefore (f g i : α) : L.Formula α :=
  (universal (implies (atom (Sum.inr ()) (Sum.inl i)) (fSameAt (Sum.inl f) (Sum.inl g) (Sum.inr ()))))

theorem fAgreeBefore_read (f g i : α) (v : α → M) :
    (fAgreeBefore f g i).Realize v ↔ IU.SmallTests.AgreeBefore (v f) (v g) (v i) := by
  simp only [fAgreeBefore, IU.SmallTests.AgreeBefore, atom_read, fSameAt_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fFirstStrategy (s r w : α) : L.Formula α :=
  (both (fMapTo s r r) (universal (universal (universal (universal (universal (implies (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl s))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inr ())))) (implies (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl s))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inr ()))) (implies (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl w)))))) (implies (fAgreeBefore (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inr ())) (fSameAt (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ()))))))))))))

theorem fFirstStrategy_read (s r w : α) (v : α → M) :
    (fFirstStrategy s r w).Realize v ↔ IU.SmallTests.FirstStrategy (v s) (v r) (v w) := by
  simp only [fFirstStrategy, IU.SmallTests.FirstStrategy, fMapTo_read, fGet_read, atom_read, fAgreeBefore_read, fSameAt_read, implies_read, universal_read, both_read, Sum.elim_inl, Sum.elim_inr]

def fSecondStrategy (s r w : α) : L.Formula α :=
  (both (fMapTo s r r) (universal (universal (universal (universal (universal (implies (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl s))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inr ())))) (implies (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl s))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inr ()))) (implies (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl w)))))) (implies (fAgreeBefore (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inr ())) (implies (fSameAt (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inr ())) (fSameAt (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ())))))))))))))

theorem fSecondStrategy_read (s r w : α) (v : α → M) :
    (fSecondStrategy s r w).Realize v ↔ IU.SmallTests.SecondStrategy (v s) (v r) (v w) := by
  simp only [fSecondStrategy, IU.SmallTests.SecondStrategy, fMapTo_read, fGet_read, atom_read, fAgreeBefore_read, fSameAt_read, implies_read, universal_read, both_read, Sum.elim_inl, Sum.elim_inr]

def fDetermined (a r w : α) : L.Formula α :=
  (either (existential (both (fFirstStrategy (Sum.inr ()) (Sum.inl r) (Sum.inl w)) (universal (universal (implies (fGet (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (fGet (Sum.inl (Sum.inl (Sum.inl a))) (Sum.inr ()) (Sum.inl (Sum.inr ())))))))) (existential (both (fSecondStrategy (Sum.inr ()) (Sum.inl r) (Sum.inl w)) (universal (universal (implies (fGet (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (neg (fGet (Sum.inl (Sum.inl (Sum.inl a))) (Sum.inl (Sum.inr ())) (Sum.inr ())))))))))

theorem fDetermined_read (a r w : α) (v : α → M) :
    (fDetermined a r w).Realize v ↔ IU.SmallTests.Determined (v a) (v r) (v w) := by
  simp only [fDetermined, IU.SmallTests.Determined, fFirstStrategy_read, fGet_read, implies_read, universal_read, both_read, existential_read, fSecondStrategy_read, neg_read, either_read, Sum.elim_inl, Sum.elim_inr]

def fAD (w : α) : L.Formula α :=
  (universal (universal (universal (implies (fPowerOf (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl w))) (Sum.inl (Sum.inl (Sum.inl w)))) (implies (fProductOf (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inr ())))) (implies (fSub (Sum.inr ()) (Sum.inl (Sum.inr ()))) (fDetermined (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl w))))))))))

theorem fAD_read (w : α) (v : α → M) :
    (fAD w).Realize v ↔ IU.SmallTests.AD (v w) := by
  simp only [fAD, IU.SmallTests.AD, fPowerOf_read, fProductOf_read, fSub_read, fDetermined_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

end
end IU.SmallTests.Code
