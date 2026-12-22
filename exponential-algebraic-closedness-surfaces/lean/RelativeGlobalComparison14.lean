module
public import RelativeSimultaneousCurve14

@[expose] public section
noncomputable section
open Set AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {L : Type} [Field L] [Algebra ℂ L] {n k r : ℕ}

theorem fiber_pair (A : Rows k n) (D : Rows n r) (b : Vec n) (u : Vec k)
    (had : A*D=0) (hab : addMap A b = u) (p : Point r) (hp : Torus p.2) :
    pairMap A (restore D b p) = graph u := by
  have row (i : Fin k) : pulledRow (A i) D = 0 := by change (A*D) i = _; rw [had]; rfl
  apply Prod.ext <;> funext i
  · change lin (A i) (restore D b p).1 = u i
    rw [lin_restore,row,show lin (A i) b = u i from congrFun hab i]
    simp [lin]
  · change chi (A i) (restore D b p).2 = Complex.exp (u i)
    rw [chi_restore _ _ _ _ hp,row,show lin (A i) b = u i from congrFun hab i]
    simp [chi]

/-- Only *global* defining equations of V must be spread. After selecting the
    irreducible factor, complex-point realization plus the constant projections
    imply the entire ideal of the specialized graph fiber. No reducedness of
    the restricted equation or scheme-theoretic base-change is assumed. -/
theorem fiber_relations_of_global {V : Set (Point n)} (hc : ClosedG V) (A : Rows k n)
    (u : Vec k) (D : Rows n r) (b : Vec n) (had : A*D=0) (hab : addMap A b = u)
    (x : Fin r → L) (G : LaurentRing L r) (hG : Irreducible G)
    (eqs : ∀ Q : MvPolynomial (Coord n) ℂ, (∀ p ∈ V, eval (coords p) Q = 0) →
      G ∣ aeval (restoreModel D b x) Q)
    (P : MvPolynomial (Coord n) ℂ)
    (hP : ∀ p ∈ above V A (graph u), eval (coords p) P = 0) :
    G ∣ aeval (restoreModel D b x) P := by
  classical
  let _ : UniqueFactorizationMonoid (LaurentRing L r) := laurent_ufd
  let I := Ideal.span ({G} : Set (LaurentRing L r))
  have hI : I.IsPrime := (Ideal.span_singleton_prime hG.ne_zero).mpr hG.prime
  let Q := LaurentRing L r ⧸ I
  let T := FractionRing Q
  let j := IsScalarTower.toAlgHom L Q T
  have inj : Function.Injective j := IsFractionRing.injective Q T
  let φ := j.comp (Ideal.Quotient.mkₐ L I)
  let z := joinedPoint x φ
  have tor := joined_torus x φ
  have ker (H : LaurentRing L r) : φ H = 0 ↔ G ∣ H := by
    change j ((Ideal.Quotient.mkₐ L I) H) = 0 ↔ _
    rw [← map_zero j,inj.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have vanish (H : MvPolynomial (Coord n) ℂ) : G ∣ aeval (restoreModel D b x) H ↔
      ∀ p ∈ pointLocus z, eval (coords (restore D b p)) H = 0 := by
    rw [← ker,evaluate_restoreModel]
    exact (restore_polynomial_pair D b tor H).zero_iff tor
  apply (vanish _).mpr
  intro p hp
  apply hP
  refine ⟨hc.2 _ (fun i => mul_ne_zero (expo_torus b i) (mon_torus D hp.1 i)) ?_,fiber_pair A D b u had hab p hp.1⟩
  intro f hf hz
  obtain ⟨H,he⟩ := as_polynomial hf
  simp_rw [he] at hz ⊢
  exact (vanish H).mp (eqs H hz) p hp

theorem split_of_global_slab {V : Set (Point n)} (hc : ClosedG V) (A : Rows k n) (u : Vec k)
    (D : Rows n (r+1)) (S : Rows (r+1) n) (b : Vec n)
    (hs : S*D = 1) (hb : addMap S b = 0) (hd : r+1 ≤ n-k) (had : A*D=0) (hab : addMap A b = u)
    (P : MvPolynomial (Coord n) ℂ) (x : Fin (r+1) → L)
    (curve : Algebra.trdeg ℂ L ≤ 1)
    (free : ∀ a : Row (r+1), a ≠ 0 → ∀ c : ℂ, (∑ i, (a i:L)*x i) ≠ algebraMap ℂ L c)
    (F E : LaurentRing L (r+1))
    (slab : ∃ G : LaurentRing L (r+1), Irreducible G ∧ G ∣ F ∧ ¬G ∣ E ∧
      (2 ≤ r+1 → ∀ a t, ¬ Associated G (single a 1 - single 0 t)))
    (eqs : ∀ Q : MvPolynomial (Coord n) ℂ,
      (∀ p ∈ V, eval (coords p) Q = 0) → F ∣ aeval (restoreModel D b x) Q)
    (openMatch : aeval (restoreModel D b x) P ∣ E) :
    SplitSurvivor V A (fun t => eval t P) u := by
  obtain ⟨G,hG,hGF,hGE,hnb⟩ := slab
  exact split_of_factor hc A u D S b hs hb hd P x curve free G hG hnb
    (fiber_relations_of_global hc A u D b had hab x G hG (fun Q hQ => hGF.trans (eqs Q hQ)))
    (fun h => hGE (h.trans openMatch))

end EAC.ResultI.Count.HP.Path.Relative
end
