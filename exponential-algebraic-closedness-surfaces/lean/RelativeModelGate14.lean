module
public import RelativeAssembly14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {n k m : ℕ}

/-- Residue-field curve and comparison of the specialized model with the
    original variety. No selected factor, point locus, or EAC conclusion occurs
    in this input. The short-character bound is on this curve's coset only. -/
def SmoothCurveComparison (V : Set (Point n)) (A : Rows k n) (P : MvPolynomial (Coord n) ℂ)
    (u : Vec k) (B : Type) [CommRing B] [Algebra ℂ B] (M : ℕ) (d : B)
    (F E : AddMonoidAlgebra (Localization.Away d) (RowZ m)) : Prop :=
  ∃ (r : ℕ) (L : Type) (_ : Field L) (_ : Algebra ℂ L)
    (η : Localization.Away d →+* L) (C : RowZ m →+ RowZ (r+1))
    (c : Multiplicative (RowZ m) →* Lˣ) (x : Fin (r+1) → L)
    (D : Rows n (r+1)) (S : Rows (r+1) n) (b : Vec n),
    (∀ t : ℂ, η (algebraMap B _ (algebraMap ℂ B t)) = algebraMap ℂ L t) ∧
    FullQ (LinearMap.range C.toIntLinearMap) ∧
    (∀ a : RowZ m, C a = 0 → (∀ i, |a i| ≤ (M:ℤ)) → a = 0) ∧
    S*D = 1 ∧ addMap S b = 0 ∧ r+1 ≤ n-k ∧ Algebra.trdeg ℂ L ≤ 1 ∧
    (∀ a : Row (r+1), a ≠ 0 → ∀ t : ℂ, (∑ i, (a i:L)*x i) ≠ algebraMap ℂ L t) ∧
    (∀ Q : MvPolynomial (Coord n) ℂ,
       (∀ p ∈ above V A (graph u), eval (coords p) Q = 0) →
       coset C c (mapRingHom _ η F) ∣ aeval (restoreModel D b x) Q) ∧
    aeval (restoreModel D b x) P ∣ coset C c (mapRingHom _ η E)

/-- Remaining purely geometric model construction: the generic relative
    hypersurface, then smooth curve comparison on a principal open of the
    slow projection. Open and graph-point quantifiers are exactly the parent's.
    It suffices to produce the comparison for arbitrary finite M and arbitrary
    nonempty principal shrink of the SAME generic base. -/
def RelativeCurveModels : Prop :=
  ∀ (n k : ℕ) (V : Set (Point n)) (A : Rows k n) (R : Point n → Prop) f,
    Surface V → Low V → Maximal V A → Request V R → Principal V R f →
    Hyp (imageClosure V A) → Fold (imageClosure V A) → AddDim (imageClosure V A) 1 →
    AtLeast V (EAC.joint A) (k+1) → ¬AtLeast V (EAC.joint A) (k+2) →
    ∃ (P : MvPolynomial (Coord n) ℂ), (∀ t, f t = eval t P) ∧
    ∃ (m : ℕ) (B H : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra ℂ B)
      (_ : Field H) (_ : Algebra B H) (_ : IsFractionRing B H)
      (F E : LaurentRing H m), Irreducible F ∧ ¬F ∣ E ∧ FullQ (supportDirections F) ∧
      ∀ M : ℕ, 1 ≤ M → ∀ d : B, d ≠ 0 → ∀ φ : Localization.Away d →+* H,
        Function.Injective φ → (∀ b : B, φ (algebraMap B _ b) = algebraMap B H b) →
        ∀ F' E' : AddMonoidAlgebra (Localization.Away d) (RowZ m),
        mapRingHom _ φ F' = F → mapRingHom _ φ E' = E →
        ∃ g, Principal (imageClosure V A)
          (fun p => ∀ u, p = graph u → SmoothCurveComparison V A P u B M d F' E') g

/-- Direct checked path to the literal relative parent node. Every slab, generic
    divisor, character, dimension, complex-realization and restoration step after
    the stated geometric input is discharged. -/
theorem relativeComponents_of_curveModels (models : RelativeCurveModels) : RelativeComponents := by
  apply relativeComponents_iff.mpr
  intro n k V A R f hV low max req prin hbase hfold hadd lo hi
  obtain ⟨P,hP,m,B,H,_,_,_,_,_,_,F,E,hF,hE,span,shrink⟩ :=
    models n k V A R f hV low max req prin hbase hfold hadd lo hi
  obtain ⟨M,hM,d,hd,φ,hφ,hcomm,F',E',ef,ee,slab⟩ := uniform_slab_test (R := B) F E hF hE span
  obtain ⟨g,hg,hne,good⟩ := shrink M hM d hd φ hφ hcomm F' E' ef ee
  refine ⟨g,hg,hne,fun p hp hgp u hu => ?_⟩
  obtain ⟨r,L,_,_,η,C,c,x,D,S,b,_,hC,short,hSD,hb,hr,cur,free,eqs,openMatch⟩ :=
    good p hp hgp u hu
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have pick := slab L η (r+1) (Nat.zero_lt_succ _) C hC short c
  rw [funext hP]
  exact split_of_slab hV.1.1 A u D S b hSD hb hr P x cur free _ _ pick eqs openMatch

end EAC.ResultI.Count.HP.Path.Relative
end
