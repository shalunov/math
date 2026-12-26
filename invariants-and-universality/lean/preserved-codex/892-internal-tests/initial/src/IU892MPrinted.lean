import IU892MRaw

/-! Explicit syntax of the model-independent statement and its realization. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
open FirstOrder Language
namespace IU.SmallTests.Code
noncomputable section
variable {M : Type*} [L.Structure M] {α : Type}

def fPrefix (P n c w : α) : L.Formula α :=
  (both (atom n w) (both (fGraph P n) (universal (universal (implies (fGet (Sum.inl (Sum.inl P)) (Sum.inl (Sum.inr ())) (Sum.inr ())) (either (fEmptySet (Sum.inr ())) (fProbability (Sum.inr ()) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w)))))))))

theorem fPrefix_read (P n c w : α) (v : α → M) :
    (fPrefix P n c w).Realize v ↔ IU.SmallTests.Prefix (v P) (v n) (v c) (v w) := by
  simp only [fPrefix, IU.SmallTests.Prefix, atom_read, fGraph_read, fGet_read, fEmptySet_read, fProbability_read, either_read, implies_read, universal_read, both_read, Sum.elim_inl, Sum.elim_inr]

def fChild (z x i y c : α) : L.Formula α :=
  (existential (both (fSucc (Sum.inr ()) (Sum.inl i)) (both (fMapTo (Sum.inl z) (Sum.inr ()) (Sum.inl c)) (both (fSub (Sum.inl x) (Sum.inl z)) (fGet (Sum.inl z) (Sum.inl i) (Sum.inl y))))))

theorem fChild_read (z x i y c : α) (v : α → M) :
    (fChild z x i y c).Realize v ↔ IU.SmallTests.Child (v z) (v x) (v i) (v y) (v c) := by
  simp only [fChild, IU.SmallTests.Child, fSucc_read, fMapTo_read, fSub_read, fGet_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fMiss (b T x i c : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl b)) (both (atom (Sum.inr ()) (Sum.inl c)) (neg (existential (both (fChild (Sum.inr ()) (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl c))) (atom (Sum.inr ()) (Sum.inl (Sum.inl T)))))))))

theorem fMiss_read (b T x i c : α) (v : α → M) :
    (fMiss b T x i c).Realize v ↔ IU.SmallTests.Miss (v b) (v T) (v x) (v i) (v c) := by
  simp only [fMiss, IU.SmallTests.Miss, atom_read, fChild_read, both_read, existential_read, neg_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fSmall (q b c w : α) : L.Formula α :=
  (either (both (fEmptySet q) (fMeagerIn b c w)) (both (neg (fEmptySet q)) (fOuterNull q b c w)))

theorem fSmall_read (q b c w : α) (v : α → M) :
    (fSmall q b c w).Realize v ↔ IU.SmallTests.Small (v q) (v b) (v c) (v w) := by
  simp only [fSmall, IU.SmallTests.Small, fEmptySet_read, fMeagerIn_read, both_read, neg_read, fOuterNull_read, either_read]

def fStep (P T x i c w : α) : L.Formula α :=
  (existential (existential (both (fGet (Sum.inl (Sum.inl P)) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr ()))) (both (fMiss (Sum.inr ()) (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl c))) (fSmall (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w)))))))

theorem fStep_read (P T x i c w : α) (v : α → M) :
    (fStep P T x i c w).Realize v ↔ IU.SmallTests.Step (v P) (v T) (v x) (v i) (v c) (v w) := by
  simp only [fStep, IU.SmallTests.Step, fGet_read, fMiss_read, fSmall_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fTower (P T n c w : α) : L.Formula α :=
  (universal (universal (implies (atom (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl n))) (implies (fMapTo (Sum.inr ()) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl c))) (equiv (atom (Sum.inr ()) (Sum.inl (Sum.inl T))) (fStep (Sum.inl (Sum.inl P)) (Sum.inl (Sum.inl T)) (Sum.inr ()) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))))))))

theorem fTower_read (P T n c w : α) (v : α → M) :
    (fTower P T n c w).Realize v ↔ IU.SmallTests.Tower (v P) (v T) (v n) (v c) (v w) := by
  simp only [fTower, IU.SmallTests.Tower, atom_read, fMapTo_read, fStep_read, equiv_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fLarge (P n a c w : α) : L.Formula α :=
  (existential (both (fTower (Sum.inl P) (Sum.inr ()) (Sum.inl n) (Sum.inl c) (Sum.inl w)) (both (existential (both (fEmptySet (Sum.inr ())) (atom (Sum.inr ()) (Sum.inl (Sum.inr ()))))) (universal (implies (fMapTo (Sum.inr ()) (Sum.inl (Sum.inl n)) (Sum.inl (Sum.inl c))) (equiv (atom (Sum.inr ()) (Sum.inl (Sum.inr ()))) (atom (Sum.inr ()) (Sum.inl (Sum.inl a)))))))))

theorem fLarge_read (P n a c w : α) (v : α → M) :
    (fLarge P n a c w).Realize v ↔ IU.SmallTests.Large (v P) (v n) (v a) (v c) (v w) := by
  simp only [fLarge, IU.SmallTests.Large, fTower_read, fEmptySet_read, atom_read, both_read, existential_read, fMapTo_read, equiv_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fFiber (t x r b c : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl b)) (both (atom (Sum.inr ()) (Sum.inl c)) (fHasBoth (Sum.inl t) (Sum.inl x) (Sum.inr ()) (Sum.inl r)))))

theorem fFiber_read (t x r b c : α) (v : α → M) :
    (fFiber t x r b c).Realize v ↔ IU.SmallTests.Fiber (v t) (v x) (v r) (v b) (v c) := by
  simp only [fFiber, IU.SmallTests.Fiber, atom_read, fHasBoth_read, both_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fThin (t x c w : α) : L.Formula α :=
  (universal (implies (atom (Sum.inr ()) (Sum.inl c)) (existential (both (fFiber (Sum.inl (Sum.inl t)) (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl c))) (fMeagerIn (Sum.inr ()) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w)))))))

theorem fThin_read (t x c w : α) (v : α → M) :
    (fThin t x c w).Realize v ↔ IU.SmallTests.Thin (v t) (v x) (v c) (v w) := by
  simp only [fThin, IU.SmallTests.Thin, atom_read, fFiber_read, fMeagerIn_read, both_read, existential_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fManyThin (P n t c w : α) : L.Formula α :=
  (existential (both (fLarge (Sum.inl P) (Sum.inl n) (Sum.inr ()) (Sum.inl c) (Sum.inl w)) (universal (implies (fMapTo (Sum.inr ()) (Sum.inl (Sum.inl n)) (Sum.inl (Sum.inl c))) (equiv (atom (Sum.inr ()) (Sum.inl (Sum.inr ()))) (fThin (Sum.inl (Sum.inl t)) (Sum.inr ()) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))))))))

theorem fManyThin_read (P n t c w : α) (v : α → M) :
    (fManyThin P n t c w).Realize v ↔ IU.SmallTests.ManyThin (v P) (v n) (v t) (v c) (v w) := by
  simp only [fManyThin, IU.SmallTests.ManyThin, fLarge_read, fMapTo_read, atom_read, fThin_read, equiv_read, implies_read, universal_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fAvoids (P n u c w : α) : L.Formula α :=
  (universal (implies (fSub (Sum.inr ()) (Sum.inl c)) (implies (fCountableIn (Sum.inr ()) (Sum.inl w)) (existential (both (fLarge (Sum.inl (Sum.inl P)) (Sum.inl (Sum.inl n)) (Sum.inr ()) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))) (universal (implies (fMapTo (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl n))) (Sum.inl (Sum.inl (Sum.inl c)))) (equiv (atom (Sum.inr ()) (Sum.inl (Sum.inr ()))) (existential (both (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl u)))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (neg (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))))))))))))

theorem fAvoids_read (P n u c w : α) (v : α → M) :
    (fAvoids P n u c w).Realize v ↔ IU.SmallTests.Avoids (v P) (v n) (v u) (v c) (v w) := by
  simp only [fAvoids, IU.SmallTests.Avoids, fSub_read, fCountableIn_read, fLarge_read, fMapTo_read, atom_read, fGet_read, neg_read, both_read, existential_read, equiv_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fFirstGood (t x N c w : α) : L.Formula α :=
  (existential (both (fMeagerIn (Sum.inr ()) (Sum.inl c) (Sum.inl w)) (universal (universal (implies (atom (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl c)))) (implies (fHasBoth (Sum.inl (Sum.inl (Sum.inl t))) (Sum.inl (Sum.inl (Sum.inl x))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (implies (neg (atom (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inr ()))))) (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl N)))))))))))

theorem fFirstGood_read (t x N c w : α) (v : α → M) :
    (fFirstGood t x N c w).Realize v ↔ IU.SmallTests.FirstGood (v t) (v x) (v N) (v c) (v w) := by
  simp only [fFirstGood, IU.SmallTests.FirstGood, fMeagerIn_read, atom_read, fHasBoth_read, neg_read, implies_read, universal_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fSecondGood (t u x N c w : α) : L.Formula α :=
  (existential (both (fMeagerIn (Sum.inr ()) (Sum.inl c) (Sum.inl w)) (universal (universal (universal (implies (atom (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl c))))) (implies (fHasBoth (Sum.inl (Sum.inl (Sum.inl (Sum.inl t)))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl x)))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ()))) (implies (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl u)))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl x)))) (Sum.inr ())) (implies (neg (atom (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl N)))) (Sum.inl (Sum.inr ())) (Sum.inr ())))))))))))

theorem fSecondGood_read (t u x N c w : α) (v : α → M) :
    (fSecondGood t u x N c w).Realize v ↔ IU.SmallTests.SecondGood (v t) (v u) (v x) (v N) (v c) (v w) := by
  simp only [fSecondGood, IU.SmallTests.SecondGood, fMeagerIn_read, atom_read, fHasBoth_read, fGet_read, neg_read, implies_read, universal_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fCoversFirst (P n t N c w : α) : L.Formula α :=
  (existential (both (fLarge (Sum.inl P) (Sum.inl n) (Sum.inr ()) (Sum.inl c) (Sum.inl w)) (universal (implies (fMapTo (Sum.inr ()) (Sum.inl (Sum.inl n)) (Sum.inl (Sum.inl c))) (equiv (atom (Sum.inr ()) (Sum.inl (Sum.inr ()))) (fFirstGood (Sum.inl (Sum.inl t)) (Sum.inr ()) (Sum.inl (Sum.inl N)) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))))))))

theorem fCoversFirst_read (P n t N c w : α) (v : α → M) :
    (fCoversFirst P n t N c w).Realize v ↔ IU.SmallTests.CoversFirst (v P) (v n) (v t) (v N) (v c) (v w) := by
  simp only [fCoversFirst, IU.SmallTests.CoversFirst, fLarge_read, fMapTo_read, atom_read, fFirstGood_read, equiv_read, implies_read, universal_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fCoversSecond (P n t u N c w : α) : L.Formula α :=
  (existential (both (fLarge (Sum.inl P) (Sum.inl n) (Sum.inr ()) (Sum.inl c) (Sum.inl w)) (universal (implies (fMapTo (Sum.inr ()) (Sum.inl (Sum.inl n)) (Sum.inl (Sum.inl c))) (equiv (atom (Sum.inr ()) (Sum.inl (Sum.inr ()))) (fSecondGood (Sum.inl (Sum.inl t)) (Sum.inl (Sum.inl u)) (Sum.inr ()) (Sum.inl (Sum.inl N)) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))))))))

theorem fCoversSecond_read (P n t u N c w : α) (v : α → M) :
    (fCoversSecond P n t u N c w).Realize v ↔ IU.SmallTests.CoversSecond (v P) (v n) (v t) (v u) (v N) (v c) (v w) := by
  simp only [fCoversSecond, IU.SmallTests.CoversSecond, fLarge_read, fMapTo_read, atom_read, fSecondGood_read, equiv_read, implies_read, universal_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fVerticalNull (nu N c w : α) : L.Formula α :=
  (both (fBorelRelation N c w) (universal (implies (atom (Sum.inr ()) (Sum.inl c)) (existential (both (fSection (Sum.inr ()) (Sum.inl (Sum.inl N)) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl c))) (fNullBorel (Sum.inl (Sum.inl nu)) (Sum.inr ()) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))))))))

theorem fVerticalNull_read (nu N c w : α) (v : α → M) :
    (fVerticalNull nu N c w).Realize v ↔ IU.SmallTests.VerticalNull (v nu) (v N) (v c) (v w) := by
  simp only [fVerticalNull, IU.SmallTests.VerticalNull, fBorelRelation_read, atom_read, fSection_read, fNullBorel_read, both_read, existential_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fFirstArm (P n t c w : α) : L.Formula α :=
  (universal (implies (fProbability (Sum.inr ()) (Sum.inl c) (Sum.inl w)) (existential (both (fNullBorel (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))) (fCoversFirst (Sum.inl (Sum.inl P)) (Sum.inl (Sum.inl n)) (Sum.inl (Sum.inl t)) (Sum.inr ()) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w)))))))

theorem fFirstArm_read (P n t c w : α) (v : α → M) :
    (fFirstArm P n t c w).Realize v ↔ IU.SmallTests.FirstArm (v P) (v n) (v t) (v c) (v w) := by
  simp only [fFirstArm, IU.SmallTests.FirstArm, fProbability_read, fNullBorel_read, fCoversFirst_read, both_read, existential_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fSecondArm (P n t h c w : α) : L.Formula α :=
  (universal (universal (implies (fMapTo (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl h)) (Sum.inl (Sum.inl c))) (implies (fAvoids (Sum.inl (Sum.inl P)) (Sum.inl (Sum.inl n)) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))) (implies (fProbability (Sum.inr ()) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))) (existential (both (fVerticalNull (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl c))) (Sum.inl (Sum.inl (Sum.inl w)))) (fCoversSecond (Sum.inl (Sum.inl (Sum.inl P))) (Sum.inl (Sum.inl (Sum.inl n))) (Sum.inl (Sum.inl (Sum.inl t))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl c))) (Sum.inl (Sum.inl (Sum.inl w)))))))))))

theorem fSecondArm_read (P n t h c w : α) (v : α → M) :
    (fSecondArm P n t h c w).Realize v ↔ IU.SmallTests.SecondArm (v P) (v n) (v t) (v h) (v c) (v w) := by
  simp only [fSecondArm, IU.SmallTests.SecondArm, fMapTo_read, fAvoids_read, fProbability_read, fVerticalNull_read, fCoversSecond_read, both_read, existential_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fSmallTestsAt (w : α) : L.Formula α :=
  (universal (universal (universal (universal (universal (universal (implies (fCantorSpace (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))))) (implies (fPrefix (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))))) (implies (fPowerOf (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) (implies (fProductOf (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) (implies (fMapTo (Sum.inr ()) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) (implies (fManyThin (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))))) (both (fFirstArm (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))))) (fSecondArm (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))))))))))))))))))

theorem fSmallTestsAt_read (w : α) (v : α → M) :
    (fSmallTestsAt w).Realize v ↔ IU.SmallTests.SmallTestsAt (v w) := by
  simp only [fSmallTestsAt, IU.SmallTests.SmallTestsAt, fCantorSpace_read, fPrefix_read, fPowerOf_read, fProductOf_read, fMapTo_read, fManyThin_read, fFirstArm_read, fSecondArm_read, both_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fInModel (w : α) : L.Formula α :=
  (implies (fOmega w) (implies (fAD w) (fSmallTestsAt w)))

theorem fInModel_read (w : α) (v : α → M) :
    (fInModel w).Realize v ↔ IU.SmallTests.InModel (v w) := by
  simp only [fInModel, IU.SmallTests.InModel, fOmega_read, fAD_read, fSmallTestsAt_read, implies_read]

end
end IU.SmallTests.Code
