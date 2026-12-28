module
public import EACTightLocus2A
public import RelativeGenericOpen14

/-!
# Theorem 2A. A complex irreducible locus in the actual fiber

The scalar structure used by the complex point locus below is moved along
the chosen coefficient isomorphism. All projected ranks are obtained for
the same locus. The inverse integral coordinate change takes its points
back to the original variety over the specified exponential base.
-/
@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial EAC.ResultI EAC.ResultI.Count.HP.Path
open EAC.ResultI.Count.HP.Path.Relative
namespace EAC.Theorem2A

variable {n k m : ℕ} {K F L : Type} [Field K] [Field F] [Field L]
  {V : Set (Point n)} {A : Rows k n} {B : Rows n k} {H : Rows m n} {D : Rows n m}

def equations (V : Set (Point n)) : Set (MvPolynomial (Coord n) ℂ) :=
  {P | ∀ p ∈ V, eval (coords p) P = 0}

def controls (V : Set (Point n)) (T : Set ℂ) :=
  ∀ {E : Type} [Field E] (f g : ℂ →+* E) (z : Coord n → E),
    EqOn f g T → (∀ P ∈ equations V, eval₂Hom f z P = 0) →
      ∀ P ∈ equations V, eval₂Hom g z P = 0

theorem finite_model (V : Set (Point n)) : ∃ T : Set ℂ, T.Finite ∧ controls V T :=
  finite_controls (equations V)

theorem restore_on_base (h₁ : A*B = 1) (h₂ : A*D = 0) (u : Vec k)
    (p : Point m) (ht : Torus p.2) :
    pairMap A (restore D (addMap B u) p) = graph u := by
  have row (i : Fin k) : pulledRow (A i) D = 0 := by
    change (A*D) i = _
    rw [h₂]
    rfl
  have hb (i : Fin k) : lin (A i) (addMap B u) = u i := by
    change addMap A (addMap B u) i = _
    rw [← add_comp,h₁,EAC.add_one]
  apply Prod.ext
  · funext i
    change lin (A i) (restore D (addMap B u) p).1 = u i
    rw [lin_restore,hb,row]
    simp [lin]
  funext i
  change chi (A i) (restore D (addMap B u) p).2 = Complex.exp (u i)
  rw [chi_restore _ _ _ _ ht,hb,row]
  simp [chi]

def restoreValue (e : ℂ →+* K) (D : Rows n m) (b : Vec n) (z : Coord m → K) :
    Coord n → K :=
  Sum.elim (fun i => e (b i) + fieldPair D z (.inl i))
    (fun i => e (Complex.exp (b i)) * fieldPair D z (.inr i))

theorem restore_value_eq [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K}
    (hc : ClosedG V) (hq : Generic V q) (he : B*A+D*H = 1) (u : Vec k)
    (e : ℂ →+* K) (hu : ∀ i, e (coords (graph u) i) = atPair q A i) :
    restoreValue e D (addMap B u) (atPair q H) = fun i => q (fun p => coords p i) := by
  have hB : e ∘ coords (graph (addMap B u)) = atPair q (B*A) := by
    have eq : e ∘ coords (graph u) = atPair q A := funext hu
    have h := fieldPair_map B (graph u) e
    rw [eq,fieldPair_comp hc hq A B] at h
    simpa only [block,graph_map] using h.symm
  funext i
  unfold restoreValue
  rw [fieldPair_comp hc hq H D]
  rcases i with i|i
  · change (e ∘ coords (graph (addMap B u))) (.inl i) + atPair q (D*H) (.inl i) = _
    rw [hB]
    unfold atPair
    rw [← map_add]
    apply q_zero hq
    intro p _
    have ha : addMap (B*A+D*H) p.1 = p.1 := by rw [he,EAC.add_one]
    change addMap (B*A) p.1 i + addMap (D*H) p.1 i = p.1 i
    exact Eq.trans (by simp [addMap,lin,add_mul,Finset.sum_add_distrib]) (congrFun ha i)
  · change (e ∘ coords (graph (addMap B u))) (.inr i) * atPair q (D*H) (.inr i) = _
    rw [hB]
    unfold atPair
    rw [← map_mul]
    apply q_zero hq
    intro p hp
    exact congrFun (show monMap (B*A) p.2 * monMap (D*H) p.2 = p.2 by
      rw [← mon_plus _ _ (hc.1 p hp),he,mon_one]) i

/-- Realization of equations, with rank tests for the residual argument
and for every integral row projection. The fixed point p of this locus
has its own argument and toric entries. -/
theorem realize_relative [Algebra L K] (e : ℂ ≃+* L) (hc : ClosedG V)
    (D : Rows n m) (b : Vec n) (z : Coord m → K) (hz : ∀ i, z (.inr i) ≠ 0)
    (hr : ∀ P ∈ equations V, eval₂Hom ((algebraMap L K).comp e.toRingHom)
      (restoreValue ((algebraMap L K).comp e.toRingHom) D b z) P = 0) :
    ∃ W : Set (Point m), ClosedG W ∧ Irred W ∧
      (∀ p ∈ W, restore D b p ∈ V) ∧
      (∀ d, AtLeast W coords d ↔ (d : Cardinal) ≤ trank L (range z)) ∧
      (∀ d, AtLeast W Prod.fst d ↔ (d : Cardinal) ≤ trank L (range (z ∘ Sum.inl))) ∧
      (∀ r, ∀ U : Rows r m, ∀ d, ProjectDim W U d ↔
        (d : Cardinal) ≤ trank L (range (fieldPair U z))) := by
  let _ : Algebra ℂ K := ((algebraMap L K).comp e.toRingHom).toAlgebra
  have h (S : Set K) : trank ℂ S = trank L S := trank_change (e := e) rfl S
  refine ⟨pointLocus z,pointLocus_closed _,pointLocus_irred hz,?_,?_,?_,?_⟩
  · intro p hp
    apply hc.2 _ (fun i => mul_ne_zero (expo_torus b i) (mon_torus D hp.1 i))
    intro f hf hzero
    obtain ⟨P,hP⟩ := as_polynomial hf
    simp_rw [hP] at hzero ⊢
    exact ((restore_polynomial_pair D b hz P).zero_iff hz).mp (hr P hzero) p hp
  · intro d
    rw [← h]
    exact point_rank_iff hz z coords (PairRegular.var z)
  · intro d
    rw [← h]
    exact point_rank_iff hz (z ∘ Sum.inl) Prod.fst (fun i => PairRegular.var z (.inl i))
  intro r U d
  rw [← h]
  exact point_rank_iff hz (fieldPair U z) (block U) (pair_regular hz U)

variable [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K}

/-- Each residual coordinate recovers the matching complement value. -/
theorem recover_complement (hx : H*B = 0) (hy : H*D = 1) (u : Vec k)
    (p : Point m) (ht : Torus p.2) :
    pairMap H (restore D (addMap B u) p) = p := by
  apply pair_restore H D _ hy _ _ ht
  rw [← add_comp,hx]
  funext i
  simp [addMap,lin]

/-- Simultaneous rank certificates on a complex irreducible subset of
the actual paired fiber. No assertion is made about all specializations. -/
theorem fiber_locus [Algebra F ℂ] [Countable F] [IsAlgClosed K]
    (hc : ClosedG V) (hq : Generic V q) (dims : k+m=n) (he : B*A+D*H = 1)
    {T : Set ℂ} (hT : controls V T) (hs : T ⊆ range (algebraMap F ℂ))
    {u : Vec k} (hu : GenericOver F (imageClosure V A) (graph u)) :
    ∃ W : Set (Point m), ClosedG W ∧ Irred W ∧
      (∀ p ∈ W, restore D (addMap B u) p ∈ V ∧
        pairMap A (restore D (addMap B u) p) = graph u ∧
        pairMap H (restore D (addMap B u) p) = p) ∧
      (∀ d, AtLeast W coords d ↔
        (d : Cardinal) ≤ trank (baseClosure (atPair q A)) (ran q (block H))) ∧
      (∀ d, AtLeast W Prod.fst d ↔
        (d : Cardinal) ≤ trank (baseClosure (atPair q A)) (axSet q H)) ∧
      (∀ r, ∀ U : Rows r m, ∀ d, ProjectDim W U d ↔
        (d : Cardinal) ≤ trank (baseClosure (atPair q A)) (ran q (block (U*H)))) := by
  obtain ⟨e,hef,hue⟩ := shift_projection hc hq hu
  let g := includeBase (atPair q A) e
  have hg : EqOn (algebraMap ℂ K) g T := by
    intro x hx
    obtain ⟨c,rfl⟩ := hs hx
    exact (hef c).symm
  have hr : ∀ P ∈ equations V,
      eval₂Hom g (restoreValue g D (addMap B u) (atPair q H)) P = 0 := by
    rw [restore_value_eq hc hq he u g hue]
    refine hT _ _ _ hg ?_
    intro P hP
    rw [← aeval_eq_eval₂Hom,← q_eval q coords]
    exact hq.1 _ hP
  obtain ⟨W,hw,hi,hm,hrk,hadd,hproj⟩ := realize_relative e hc D (addMap B u)
    (atPair q H) (pair_nonzero hc hq H) hr
  obtain ⟨hAB,hAD,hHB,hHD⟩ := complement_blocks A B H D dims he
  refine ⟨W,hw,hi,fun p hp => ⟨hm p hp, restore_on_base hAB hAD u p (hw.1 p hp),
    recover_complement hHB hHD u p (hw.1 p hp)⟩,hrk,hadd,?_⟩
  intro r U d
  have hh := hproj r U d
  rw [fieldPair_comp hc hq H U] at hh
  exact hh

end EAC.Theorem2A
end
