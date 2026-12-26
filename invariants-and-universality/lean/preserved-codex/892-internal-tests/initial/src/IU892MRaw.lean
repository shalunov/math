import IU892MPure

/-! Explicit syntax of the model-independent statement and its realization. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
open FirstOrder Language
namespace IU.SmallTests.Code
noncomputable section
variable {M : Type*} [L.Structure M] {α : Type}

def fDiffSet (b x a : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl b)) (both (atom (Sum.inr ()) (Sum.inl x)) (neg (atom (Sum.inr ()) (Sum.inl a))))))

theorem fDiffSet_read (b x a : α) (v : α → M) :
    (fDiffSet b x a).Realize v ↔ IU.SmallTests.DiffSet (v b) (v x) (v a) := by
  simp only [fDiffSet, IU.SmallTests.DiffSet, atom_read, neg_read, both_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fJoinSet (b x a : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl b)) (either (atom (Sum.inr ()) (Sum.inl x)) (atom (Sum.inr ()) (Sum.inl a)))))

theorem fJoinSet_read (b x a : α) (v : α → M) :
    (fJoinSet b x a).Realize v ↔ IU.SmallTests.JoinSet (v b) (v x) (v a) := by
  simp only [fJoinSet, IU.SmallTests.JoinSet, atom_read, either_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fDisjointIn (a b : α) : L.Formula α :=
  (universal (implies (atom (Sum.inr ()) (Sum.inl a)) (neg (atom (Sum.inr ()) (Sum.inl b)))))

theorem fDisjointIn_read (a b : α) (v : α → M) :
    (fDisjointIn a b).Realize v ↔ IU.SmallTests.DisjointIn (v a) (v b) := by
  simp only [fDisjointIn, IU.SmallTests.DisjointIn, atom_read, neg_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fSeqUnion (b f w : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl b)) (existential (existential (both (atom (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl w)))) (both (fGet (Sum.inl (Sum.inl (Sum.inl f))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (atom (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))))))))

theorem fSeqUnion_read (b f w : α) (v : α → M) :
    (fSeqUnion b f w).Realize v ↔ IU.SmallTests.SeqUnion (v b) (v f) (v w) := by
  simp only [fSeqUnion, IU.SmallTests.SeqUnion, atom_read, fGet_read, both_read, existential_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fSigmaIn (s x w : α) : L.Formula α :=
  (both (universal (implies (atom (Sum.inr ()) (Sum.inl s)) (fSub (Sum.inr ()) (Sum.inl x)))) (both (atom x s) (both (universal (universal (implies (atom (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl s))) (implies (fDiffSet (Sum.inr ()) (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inr ()))) (atom (Sum.inr ()) (Sum.inl (Sum.inl s))))))) (both (universal (universal (universal (implies (atom (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl s)))) (implies (atom (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl s)))) (implies (fJoinSet (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ()))) (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl s)))))))))) (universal (universal (implies (fMapTo (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl w)) (Sum.inl (Sum.inl s))) (implies (fSeqUnion (Sum.inr ()) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl w))) (atom (Sum.inr ()) (Sum.inl (Sum.inl s)))))))))))

theorem fSigmaIn_read (s x w : α) (v : α → M) :
    (fSigmaIn s x w).Realize v ↔ IU.SmallTests.SigmaIn (v s) (v x) (v w) := by
  simp only [fSigmaIn, IU.SmallTests.SigmaIn, atom_read, fSub_read, implies_read, universal_read, fDiffSet_read, fJoinSet_read, fMapTo_read, fSeqUnion_read, both_read, Sum.elim_inl, Sum.elim_inr]

def fCylinder (a t c : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl a)) (both (atom (Sum.inr ()) (Sum.inl c)) (fSub (Sum.inl t) (Sum.inr ())))))

theorem fCylinder_read (a t c : α) (v : α → M) :
    (fCylinder a t c).Realize v ↔ IU.SmallTests.Cylinder (v a) (v t) (v c) := by
  simp only [fCylinder, IU.SmallTests.Cylinder, atom_read, fSub_read, both_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fBaseSigma (s c w : α) : L.Formula α :=
  (both (fSigmaIn s c w) (universal (universal (implies (fWord (Sum.inr ()) (Sum.inl (Sum.inl w))) (implies (fCylinder (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl c))) (atom (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl s))))))))

theorem fBaseSigma_read (s c w : α) (v : α → M) :
    (fBaseSigma s c w).Realize v ↔ IU.SmallTests.BaseSigma (v s) (v c) (v w) := by
  simp only [fBaseSigma, IU.SmallTests.BaseSigma, fSigmaIn_read, fWord_read, fCylinder_read, atom_read, implies_read, universal_read, both_read, Sum.elim_inl, Sum.elim_inr]

def fBorelSet (a c w : α) : L.Formula α :=
  (both (fSub a c) (universal (implies (fBaseSigma (Sum.inr ()) (Sum.inl c) (Sum.inl w)) (atom (Sum.inl a) (Sum.inr ())))))

theorem fBorelSet_read (a c w : α) (v : α → M) :
    (fBorelSet a c w).Realize v ↔ IU.SmallTests.BorelSet (v a) (v c) (v w) := by
  simp only [fBorelSet, IU.SmallTests.BorelSet, fSub_read, fBaseSigma_read, atom_read, implies_read, universal_read, both_read, Sum.elim_inl, Sum.elim_inr]

def fBorels (s c w : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl s)) (fBorelSet (Sum.inr ()) (Sum.inl c) (Sum.inl w))))

theorem fBorels_read (s c w : α) (v : α → M) :
    (fBorels s c w).Realize v ↔ IU.SmallTests.Borels (v s) (v c) (v w) := by
  simp only [fBorels, IU.SmallTests.Borels, atom_read, fBorelSet_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fSquareSigma (s h c w : α) : L.Formula α :=
  (both (fSigmaIn s h w) (universal (universal (universal (universal (universal (implies (fWord (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl w)))))) (implies (fWord (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl w)))))) (implies (fCylinder (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl c)))))) (implies (fCylinder (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl c)))))) (implies (fProductOf (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (atom (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl s)))))))))))))))))

theorem fSquareSigma_read (s h c w : α) (v : α → M) :
    (fSquareSigma s h c w).Realize v ↔ IU.SmallTests.SquareSigma (v s) (v h) (v c) (v w) := by
  simp only [fSquareSigma, IU.SmallTests.SquareSigma, fSigmaIn_read, fWord_read, fCylinder_read, fProductOf_read, atom_read, implies_read, universal_read, both_read, Sum.elim_inl, Sum.elim_inr]

def fBorelRelation (d c w : α) : L.Formula α :=
  (existential (both (fProductOf (Sum.inr ()) (Sum.inl c) (Sum.inl c)) (both (fSub (Sum.inl d) (Sum.inr ())) (universal (implies (fSquareSigma (Sum.inr ()) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))) (atom (Sum.inl (Sum.inl d)) (Sum.inr ())))))))

theorem fBorelRelation_read (d c w : α) (v : α → M) :
    (fBorelRelation d c w).Realize v ↔ IU.SmallTests.BorelRelation (v d) (v c) (v w) := by
  simp only [fBorelRelation, IU.SmallTests.BorelRelation, fProductOf_read, fSub_read, fSquareSigma_read, atom_read, implies_read, universal_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fSection (b d t c : α) : L.Formula α :=
  (universal (equiv (atom (Sum.inr ()) (Sum.inl b)) (both (atom (Sum.inr ()) (Sum.inl c)) (fGet (Sum.inl d) (Sum.inl t) (Sum.inr ())))))

theorem fSection_read (b d t c : α) (v : α → M) :
    (fSection b d t c).Realize v ↔ IU.SmallTests.Section (v b) (v d) (v t) (v c) := by
  simp only [fSection, IU.SmallTests.Section, atom_read, fGet_read, both_read, equiv_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fNowhere (a c w : α) : L.Formula α :=
  (both (fSub a c) (universal (implies (fWord (Sum.inr ()) (Sum.inl w)) (existential (both (fWord (Sum.inr ()) (Sum.inl (Sum.inl w))) (both (fSub (Sum.inl (Sum.inr ())) (Sum.inr ())) (universal (implies (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl a)))) (neg (fSub (Sum.inl (Sum.inr ())) (Sum.inr ())))))))))))

theorem fNowhere_read (a c w : α) (v : α → M) :
    (fNowhere a c w).Realize v ↔ IU.SmallTests.Nowhere (v a) (v c) (v w) := by
  simp only [fNowhere, IU.SmallTests.Nowhere, fSub_read, fWord_read, atom_read, neg_read, implies_read, universal_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fMeagerIn (a c w : α) : L.Formula α :=
  (both (fSub a c) (existential (both (fGraph (Sum.inr ()) (Sum.inl w)) (both (universal (universal (implies (fGet (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (fNowhere (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl c))) (Sum.inl (Sum.inl (Sum.inl w))))))) (universal (implies (atom (Sum.inr ()) (Sum.inl (Sum.inl a))) (existential (existential (both (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (atom (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())))))))))))

theorem fMeagerIn_read (a c w : α) (v : α → M) :
    (fMeagerIn a c w).Realize v ↔ IU.SmallTests.MeagerIn (v a) (v c) (v w) := by
  simp only [fMeagerIn, IU.SmallTests.MeagerIn, fSub_read, fGraph_read, fGet_read, fNowhere_read, implies_read, universal_read, atom_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fOpenIn (a c w : α) : L.Formula α :=
  (both (fSub a c) (universal (implies (atom (Sum.inr ()) (Sum.inl a)) (existential (both (fWord (Sum.inr ()) (Sum.inl (Sum.inl w))) (both (fSub (Sum.inr ()) (Sum.inl (Sum.inr ()))) (universal (implies (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl c)))) (implies (fSub (Sum.inl (Sum.inr ())) (Sum.inr ())) (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl a)))))))))))))

theorem fOpenIn_read (a c w : α) (v : α → M) :
    (fOpenIn a c w).Realize v ↔ IU.SmallTests.OpenIn (v a) (v c) (v w) := by
  simp only [fOpenIn, IU.SmallTests.OpenIn, fSub_read, atom_read, fWord_read, implies_read, universal_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fBaireIn (a c w : α) : L.Formula α :=
  (both (fSub a c) (existential (existential (both (fOpenIn (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))) (both (fMeagerIn (Sum.inr ()) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))) (universal (implies (neg (atom (Sum.inr ()) (Sum.inl (Sum.inr ())))) (equiv (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl a)))) (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))))))))))))

theorem fBaireIn_read (a c w : α) (v : α → M) :
    (fBaireIn a c w).Realize v ↔ IU.SmallTests.BaireIn (v a) (v c) (v w) := by
  simp only [fBaireIn, IU.SmallTests.BaireIn, fSub_read, fOpenIn_read, fMeagerIn_read, atom_read, neg_read, equiv_read, implies_read, universal_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fPositive (d : α) : L.Formula α :=
  (existential (atom (Sum.inr ()) (Sum.inl d)))

theorem fPositive_read (d : α) (v : α → M) :
    (fPositive d).Realize v ↔ IU.SmallTests.Positive (v d) := by
  simp only [fPositive, IU.SmallTests.Positive, atom_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fOne (o : α) : L.Formula α :=
  (existential (both (fEmptySet (Sum.inr ())) (fSucc (Sum.inl o) (Sum.inr ()))))

theorem fOne_read (o : α) (v : α → M) :
    (fOne o).Realize v ↔ IU.SmallTests.One (v o) := by
  simp only [fOne, IU.SmallTests.One, fEmptySet_read, fSucc_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fRatCode (n d w : α) : L.Formula α :=
  (both (atom n w) (both (atom d w) (fPositive d)))

theorem fRatCode_read (n d w : α) (v : α → M) :
    (fRatCode n d w).Realize v ↔ IU.SmallTests.RatCode (v n) (v d) (v w) := by
  simp only [fRatCode, IU.SmallTests.RatCode, atom_read, fPositive_read, both_read]

def fSmaller (a b : α) : L.Formula α :=
  (existential (both (fMapTo (Sum.inr ()) (Sum.inl a) (Sum.inl b)) (both (fInjectiveOn (Sum.inr ())) (existential (both (atom (Sum.inr ()) (Sum.inl (Sum.inl b))) (universal (neg (fGet (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()) (Sum.inl (Sum.inr ()))))))))))

theorem fSmaller_read (a b : α) (v : α → M) :
    (fSmaller a b).Realize v ↔ IU.SmallTests.Smaller (v a) (v b) := by
  simp only [fSmaller, IU.SmallTests.Smaller, fMapTo_read, fInjectiveOn_read, atom_read, fGet_read, neg_read, universal_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fRatLess (i j k l : α) : L.Formula α :=
  (existential (existential (both (fProductOf (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl l))) (both (fProductOf (Sum.inr ()) (Sum.inl (Sum.inl k)) (Sum.inl (Sum.inl j))) (fSmaller (Sum.inl (Sum.inr ())) (Sum.inr ()))))))

theorem fRatLess_read (i j k l : α) (v : α → M) :
    (fRatLess i j k l).Realize v ↔ IU.SmallTests.RatLess (v i) (v j) (v k) (v l) := by
  simp only [fRatLess, IU.SmallTests.RatLess, fProductOf_read, fSmaller_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fSumNat (h i j : α) : L.Formula α :=
  (existential (existential (existential (existential (existential (existential (existential (both (fEmptySet (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) (both (fSucc (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))) (both (fSingleton (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))))) (both (fProductOf (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))))) (both (fProductOf (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))))))) (both (fJoinSet (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inr ())))) (both (fMapTo (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl h))))))) (Sum.inl (Sum.inr ()))) (both (fInjectiveOn (Sum.inr ())) (universal (implies (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ())))) (existential (fGet (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()) (Sum.inl (Sum.inr ())))))))))))))))))))))

theorem fSumNat_read (h i j : α) (v : α → M) :
    (fSumNat h i j).Realize v ↔ IU.SmallTests.SumNat (v h) (v i) (v j) := by
  simp only [fSumNat, IU.SmallTests.SumNat, fEmptySet_read, fSucc_read, fSingleton_read, fProductOf_read, fJoinSet_read, fMapTo_read, fInjectiveOn_read, atom_read, fGet_read, existential_read, implies_read, universal_read, both_read, Sum.elim_inl, Sum.elim_inr]

def fUnitCut (r w : α) : L.Formula α :=
  (both (universal (implies (atom (Sum.inr ()) (Sum.inl r)) (existential (existential (both (fRatCode (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl w)))) (both (atom (Sum.inl (Sum.inr ())) (Sum.inr ())) (fOP (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ())))))))) (both (universal (universal (universal (universal (implies (fRatCode (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))) (implies (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl r)))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (implies (fRatLess (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl r)))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inr ()))))))))))) (universal (universal (implies (fGet (Sum.inl (Sum.inl r)) (Sum.inl (Sum.inr ())) (Sum.inr ())) (existential (existential (both (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl r)))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (fRatLess (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ()))))))))))

theorem fUnitCut_read (r w : α) (v : α → M) :
    (fUnitCut r w).Realize v ↔ IU.SmallTests.UnitCut (v r) (v w) := by
  simp only [fUnitCut, IU.SmallTests.UnitCut, atom_read, fRatCode_read, fOP_read, both_read, existential_read, implies_read, universal_read, fGet_read, fRatLess_read, Sum.elim_inl, Sum.elim_inr]

def fBelowSum (i j a b w : α) : L.Formula α :=
  (existential (existential (existential (existential (both (fRatCode (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))) (both (atom (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))) (both (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))) (both (either (fEmptySet (Sum.inl (Sum.inl (Sum.inr ())))) (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (both (either (fEmptySet (Sum.inl (Sum.inr ()))) (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl b)))) (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (both (fSumNat (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ()))) (fRatLess (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))))))))))))

theorem fBelowSum_read (i j a b w : α) (v : α → M) :
    (fBelowSum i j a b w).Realize v ↔ IU.SmallTests.BelowSum (v i) (v j) (v a) (v b) (v w) := by
  simp only [fBelowSum, IU.SmallTests.BelowSum, fRatCode_read, atom_read, fEmptySet_read, fGet_read, either_read, fSumNat_read, fRatLess_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fAddCuts (r a b w : α) : L.Formula α :=
  (universal (universal (implies (fRatCode (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl w))) (equiv (fGet (Sum.inl (Sum.inl r)) (Sum.inl (Sum.inr ())) (Sum.inr ())) (fBelowSum (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) (Sum.inl (Sum.inl w)))))))

theorem fAddCuts_read (r a b w : α) (v : α → M) :
    (fAddCuts r a b w).Realize v ↔ IU.SmallTests.AddCuts (v r) (v a) (v b) (v w) := by
  simp only [fAddCuts, IU.SmallTests.AddCuts, fRatCode_read, fGet_read, fBelowSum_read, equiv_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fIncreasing (f : α) : L.Formula α :=
  (universal (universal (universal (universal (implies (atom (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inr ())))) (implies (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl f)))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inr ()))) (implies (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl f)))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())) (fSub (Sum.inl (Sum.inr ())) (Sum.inr ())))))))))

theorem fIncreasing_read (f : α) (v : α → M) :
    (fIncreasing f).Realize v ↔ IU.SmallTests.Increasing (v f) := by
  simp only [fIncreasing, IU.SmallTests.Increasing, atom_read, fGet_read, fSub_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fPositiveAt (mu a i j : α) : L.Formula α :=
  (existential (both (fGet (Sum.inl mu) (Sum.inl a) (Sum.inr ())) (fGet (Sum.inr ()) (Sum.inl i) (Sum.inl j))))

theorem fPositiveAt_read (mu a i j : α) (v : α → M) :
    (fPositiveAt mu a i j).Realize v ↔ IU.SmallTests.PositiveAt (v mu) (v a) (v i) (v j) := by
  simp only [fPositiveAt, IU.SmallTests.PositiveAt, fGet_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fProbabilityOn (mu s c w : α) : L.Formula α :=
  (both (fGraph mu s) (both (universal (universal (implies (fGet (Sum.inl (Sum.inl mu)) (Sum.inl (Sum.inr ())) (Sum.inr ())) (fUnitCut (Sum.inr ()) (Sum.inl (Sum.inl w)))))) (both (universal (universal (implies (fEmptySet (Sum.inl (Sum.inr ()))) (implies (fGet (Sum.inl (Sum.inl mu)) (Sum.inl (Sum.inr ())) (Sum.inr ())) (fEmptySet (Sum.inr ())))))) (both (universal (universal (implies (fRatCode (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl w))) (implies (atom (Sum.inl (Sum.inr ())) (Sum.inr ())) (fPositiveAt (Sum.inl (Sum.inl mu)) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inr ())) (Sum.inr ())))))) (both (universal (universal (universal (universal (universal (universal (implies (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl mu)))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (Sum.inl (Sum.inr ()))) (implies (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl mu)))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (Sum.inr ())) (implies (fDisjointIn (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (implies (fJoinSet (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (implies (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl mu)))))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inr ())))) (fAddCuts (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl w)))))))))))))))))) (universal (universal (universal (universal (implies (fMapTo (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl w)))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl s))))) (implies (fIncreasing (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))) (implies (fSeqUnion (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))) (implies (fRatCode (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))) (equiv (fPositiveAt (Sum.inl (Sum.inl (Sum.inl (Sum.inl mu)))) (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (existential (existential (both (fGet (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))))) (Sum.inl (Sum.inr ())) (Sum.inr ())) (fPositiveAt (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl mu)))))) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) (Sum.inl (Sum.inl (Sum.inr ())))))))))))))))))))))

theorem fProbabilityOn_read (mu s c w : α) (v : α → M) :
    (fProbabilityOn mu s c w).Realize v ↔ IU.SmallTests.ProbabilityOn (v mu) (v s) (v c) (v w) := by
  simp only [fProbabilityOn, IU.SmallTests.ProbabilityOn, fGraph_read, fGet_read, fUnitCut_read, implies_read, universal_read, fEmptySet_read, fRatCode_read, atom_read, fPositiveAt_read, fDisjointIn_read, fJoinSet_read, fAddCuts_read, fMapTo_read, fIncreasing_read, fSeqUnion_read, both_read, existential_read, equiv_read, Sum.elim_inl, Sum.elim_inr]

def fProbability (mu c w : α) : L.Formula α :=
  (existential (both (fBorels (Sum.inr ()) (Sum.inl c) (Sum.inl w)) (fProbabilityOn (Sum.inl mu) (Sum.inr ()) (Sum.inl c) (Sum.inl w))))

theorem fProbability_read (mu c w : α) (v : α → M) :
    (fProbability mu c w).Realize v ↔ IU.SmallTests.Probability (v mu) (v c) (v w) := by
  simp only [fProbability, IU.SmallTests.Probability, fBorels_read, fProbabilityOn_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fNullBorel (mu a c w : α) : L.Formula α :=
  (both (fBorelSet a c w) (existential (both (fGet (Sum.inl mu) (Sum.inl a) (Sum.inr ())) (fEmptySet (Sum.inr ())))))

theorem fNullBorel_read (mu a c w : α) (v : α → M) :
    (fNullBorel mu a c w).Realize v ↔ IU.SmallTests.NullBorel (v mu) (v a) (v c) (v w) := by
  simp only [fNullBorel, IU.SmallTests.NullBorel, fBorelSet_read, fGet_read, fEmptySet_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

def fOuterNull (mu a c w : α) : L.Formula α :=
  (both (fSub a c) (universal (implies (atom (Sum.inr ()) (Sum.inl w)) (implies (fPositive (Sum.inr ())) (existential (existential (both (fBorelSet (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl (Sum.inl c))) (Sum.inl (Sum.inl (Sum.inl w)))) (both (fSub (Sum.inl (Sum.inl (Sum.inl a))) (Sum.inl (Sum.inr ()))) (both (fOne (Sum.inr ())) (neg (fPositiveAt (Sum.inl (Sum.inl (Sum.inl mu))) (Sum.inl (Sum.inr ())) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))))))))))))))

theorem fOuterNull_read (mu a c w : α) (v : α → M) :
    (fOuterNull mu a c w).Realize v ↔ IU.SmallTests.OuterNull (v mu) (v a) (v c) (v w) := by
  simp only [fOuterNull, IU.SmallTests.OuterNull, fSub_read, atom_read, fPositive_read, fBorelSet_read, fOne_read, fPositiveAt_read, neg_read, both_read, existential_read, implies_read, universal_read, Sum.elim_inl, Sum.elim_inr]

def fCompleted (mu a c w : α) : L.Formula α :=
  (both (fSub a c) (existential (existential (both (fBorelSet (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))) (both (fNullBorel (Sum.inl (Sum.inl mu)) (Sum.inr ()) (Sum.inl (Sum.inl c)) (Sum.inl (Sum.inl w))) (universal (implies (neg (atom (Sum.inr ()) (Sum.inl (Sum.inr ())))) (equiv (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl a)))) (atom (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ()))))))))))))

theorem fCompleted_read (mu a c w : α) (v : α → M) :
    (fCompleted mu a c w).Realize v ↔ IU.SmallTests.Completed (v mu) (v a) (v c) (v w) := by
  simp only [fCompleted, IU.SmallTests.Completed, fSub_read, fBorelSet_read, fNullBorel_read, atom_read, neg_read, equiv_read, implies_read, universal_read, both_read, existential_read, Sum.elim_inl, Sum.elim_inr]

end
end IU.SmallTests.Code
