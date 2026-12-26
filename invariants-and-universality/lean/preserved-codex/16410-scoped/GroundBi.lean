import GroupUniversality
import Mathlib.Topology.Algebra.SeparationQuotient.Basic

/-!
For the positive metrizable SIN half of §16.4.10. Extend the existing
singleton-history construction by transferring conjugacy invariance of
rational balls. This ensures right invariance on the host itself.
-/

set_option autoImplicit false
set_option warningAsError true

universe u

namespace InvariantsUniversality.OmittedGroup.Bi
noncomputable section

open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
open FamilyLeftCompletion ModelHistory

variable {A I M : Type u} [Group A]

/-- The exact additional universal sentences needed for bi-invariance. -/
def Invariant (P : RationalBallSystem A I) : Prop :=
  ∀ i q (a x : A), P.test i q (a⁻¹ * x * a) ↔ P.test i q x

theorem invariant_transfer (P : RationalBallSystem A I) (hP : Invariant P)
    [(BallLanguage I).Structure M]
    (h : @Theory.Model (BallLanguage I) M inferInstance
      (@Language.completeTheory (BallLanguage I) A (ballStructure P.test))) :
    @Invariant M I (groupOfBallModel P.test h) (ballSystemOfModel P h) := by
  let : (BallLanguage I).Structure A := ballStructure P.test
  let : M ⊨ (BallLanguage I).completeTheory A := h
  intro i q a x
  let w (j : Fin 2) : (BallLanguage I).Term (Fin 2) := .var j
  let c := groupMulTerm (groupMulTerm (groupInvTerm (w 0)) (w 1)) (w 0)
  have ht := realize_all_transfer ((ballFormula i q c).iff (ballFormula i q (w 1)))
    (A := A) (M := M) (fun z => by
      simpa only [Formula.realize_iff, realize_ballFormula, c, w, realize_groupInvTerm,
        realize_groupMulTerm, Term.realize_var, interpreted_inv, interpreted_mul,
        interpreted_ball] using hP i q (z 0) (z 1)) ![a,x]
  simp only [Formula.realize_iff, realize_ballFormula, c, w, realize_groupInvTerm,
    realize_groupMulTerm, Term.realize_var] at ht
  exact ht

/-- Transfer a single homomorphism into a fixed universal model.
We retain the model so its universal conjugacy sentences remain available. -/
theorem transfer_guest (P : RationalBallSystem A I) {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hI : #I < κ)
    (N : (@Language.completeTheory (BallLanguage I) A (ballStructure P.test)).ModelType.{u,u,u})
    (hN : ∀ S : (@Language.completeTheory (BallLanguage I) A (ballStructure P.test)).ModelType.{u,u,u},
      #S ≤ κ → Nonempty (S ↪ₑ[BallLanguage I] N))
    {G : Type u} [Group G] (e : G →* A) (hG : #G ≤ κ) :
    letI := groupOfBallModel P.test (M := N) N.is_model
    ∃ f : G →* N, ∀ i q x, readBall i q (f x) ↔ P.test i q (e x) := by
  let L := BallLanguage I
  let : L.Structure A := ballStructure P.test
  let : Group N := groupOfBallModel P.test (M := N) N.is_model
  obtain ⟨S,hS,hcard⟩ := small_model_containing (L := L) hκ.le (ballLanguage_card_lt hκ hI).le
    (Set.range e) (Cardinal.mk_range_le.trans hG)
  let l (x : G) : S := ⟨e x, hS ⟨x,rfl⟩⟩
  let : Nonempty S := ⟨l 1⟩
  let : S ⊨ L.completeTheory A :=
    (S.subtype.theory_model_iff (L.completeTheory A)).mpr inferInstance
  obtain ⟨n'⟩ := hN (Theory.ModelType.of (L.completeTheory A) S) hcard
  let n : S ↪ₑ[L] N := n'
  have hone : n (l 1) = (1 : N) := by
    have hl : l 1 = Structure.funMap (L := L) GroupSymbol.one Fin.elim0 :=
      Subtype.ext (map_one e)
    change n (l 1) = readOne (I := I)
    rw [hl, n.map_fun]
    unfold readOne
    congr 1
    funext j
    exact Fin.elim0 j
  have hmul (x y : G) : n (l (x*y)) = n (l x) * n (l y) := by
    have hl : l (x*y) = Structure.funMap (L := L) GroupSymbol.mul ![l x,l y] :=
      Subtype.ext (map_mul e x y)
    change n (l (x*y)) = readMul (I := I) (n (l x)) (n (l y))
    rw [hl, n.map_fun]
    unfold readMul
    congr 1
    funext j
    fin_cases j <;> rfl
  refine ⟨⟨⟨fun x => n (l x),hone⟩,hmul⟩, ?_⟩
  intro i q x
  change readBall i q (n (l x)) ↔ readBall i q (S.subtype (l x))
  let φ := ballFormula i q (Term.var () : L.Term Unit)
  have tr := (n.map_formula φ (fun _ => l x)).trans
    (S.subtype.map_formula φ (fun _ => l x)).symm
  simpa only [φ, realize_ballFormula, Term.realize_var, Function.comp_apply] using tr

theorem invariant_product {J : Type u} {G : J → Type u} [∀ j, Group (G j)]
    (Q : ∀ j, GaugeFamily (G j) I)
    (hl : ∀ j i a x y, (Q j).d i (a*x) (a*y) = (Q j).d i x y)
    (hr : ∀ j i a x y, (Q j).d i (x*a) (y*a) = (Q j).d i x y) :
    Invariant (restrictedBalls Q hl) := by
  intro i q a x
  change restrictedLength Q i (a⁻¹ * x * a) < (q : ℝ) ↔ restrictedLength Q i x < (q : ℝ)
  rw [restrictedLength_lt_iff, restrictedLength_lt_iff]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  have he : (Q j).d i 1 ((a⁻¹ * x * a).val j) = (Q j).d i 1 (x.val j) := by
    change (Q j).d i 1 ((a.val j)⁻¹ * x.val j * a.val j) = _
    calc
      _ = (Q j).d i ((a.val j)⁻¹ * 1 * a.val j) ((a.val j)⁻¹ * x.val j * a.val j) := by simp
      _ = _ := (hr _ _ _ _ _).trans (hl _ _ _ _ _)
  rw [he]

theorem finitePart_right (P : RationalBallSystem A I) (hp : Invariant P)
    (i : I) (a x y : finitePart P) :
    (gaugesOfBalls P).d i (x * a) (y * a) = (gaugesOfBalls P).d i x y := by
  change ballLength P i ((x * a)⁻¹ * (y * a)) = ballLength P i (x⁻¹ * y)
  rw [show (x * a)⁻¹ * (y * a) = a⁻¹ * (x⁻¹ * y) * a by simp [mul_inv_rev, mul_assoc] ]
  apply congrArg sInf
  unfold radii
  apply congrArg (Set.image _)
  ext q
  exact and_congr_right fun _ => hp i q a.val (x⁻¹ * y).val

theorem uniform_of_bi [PseudoMetricSpace A]
    (hl : ∀ a x y : A, dist (a*x) (a*y) = dist x y)
    (hr : ∀ a x y : A, dist (x*a) (y*a) = dist x y) : IsUniformGroup A := by
  apply IsUniformGroup.mk'
  · apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    refine ⟨ε/2, half_pos hε, ?_⟩
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    have he : max (dist x a) (dist y b) < ε/2 := h
    refine (dist_triangle (x*y) (a*y) (a*b)).trans_lt ?_
    rw [hr, hl]
    exact (add_lt_add (max_lt_iff.mp he).1 (max_lt_iff.mp he).2).trans_eq (add_halves ε)
  · apply Isometry.uniformContinuous
    apply Isometry.of_dist_eq
    intro x y
    rw [← hl x, mul_inv_cancel, ← hr y, one_mul, inv_mul_cancel_right, dist_comm]

theorem finitePart_guest {G : Type u} [Group G] (P : RationalBallSystem A I)
    (f : G →* A) (Q : GaugeFamily G I)
    (hl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y)
    (h : ∀ i q x, P.test i q (f x) ↔ Q.d i 1 x < (q : ℝ)) :
    ∃ g : G →* finitePart P, ∀ i x y, (gaugesOfBalls P).d i (g x) (g y) = Q.d i x y := by
  have hf (x : G) : f x ∈ finitePart P := by
    intro i
    obtain ⟨q,hq⟩ := exists_rat_gt (Q.d i 1 x)
    exact ⟨q, q, ⟨Rat.cast_pos.mp ((gaugeNonneg Q i 1 x).trans_lt hq),
      (h i q x).mpr hq⟩, rfl⟩
  let g := f.codRestrict (finitePart P) hf
  refine ⟨g, ?_⟩
  intro i x y
  change ballLength P i ((g x)⁻¹ * g y) = Q.d i x y
  rw [← map_inv, ← map_mul]
  refine ballLength_eq_of_exact P i _ (gaugeNonneg Q i x y) ?_
  intro q _
  have he := hl i x 1 (x⁻¹ * y)
  rw [mul_one, mul_inv_cancel_left] at he
  rw [he]
  exact h i q (x⁻¹ * y)

/-- Separate the pseudometric, retaining the distances on all guests. -/
theorem separate [PseudoMetricSpace A]
    (hl : ∀ a x y : A, dist (a*x) (a*y) = dist x y)
    (hr : ∀ a x y : A, dist (x*a) (y*a) = dist x y) :
    ∃ (H : Type u) (gH : Group H) (mH : MetricSpace H),
      letI := gH
      letI := mH
      IsTopologicalGroup H ∧ #H ≤ #A ∧
      (∀ a x y : H, dist (a*x) (a*y) = dist x y) ∧
      (∀ a x y : H, dist (x*a) (y*a) = dist x y) ∧
      ∃ f : A →* H, ∀ x y, dist (f x) (f y) = dist x y := by
  let : IsUniformGroup A := uniform_of_bi hl hr
  let H := SeparationQuotient A
  have sur : Surjective (SeparationQuotient.mk : A → H) := SeparationQuotient.surjective_mk
  refine ⟨H, inferInstance, inferInstance, inferInstance, mk_le_of_surjective sur,
    ?_, ?_, SeparationQuotient.mkMonoidHom, SeparationQuotient.dist_mk⟩
  · intro a x y
    obtain ⟨a,rfl⟩ := sur a
    obtain ⟨x,rfl⟩ := sur x
    obtain ⟨y,rfl⟩ := sur y
    exact hl a x y
  · intro a x y
    obtain ⟨a,rfl⟩ := sur a
    obtain ⟨x,rfl⟩ := sur x
    obtain ⟨y,rfl⟩ := sur y
    exact hr a x y

/-- A single bi-invariant metric host for the entire family. No density
bound is needed here because the caller presents the full guest groups. -/
theorem metric_templates {J : Type u} {G : J → Type u} [∀ j, Group (G j)]
    (Q : ∀ j, GaugeFamily (G j) OneGaugeIndex.{u})
    (hl : ∀ j i a x y, (Q j).d i (a*x) (a*y) = (Q j).d i x y)
    (hr : ∀ j i a x y, (Q j).d i (x*a) (y*a) = (Q j).d i x y)
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hpow : (2 : Cardinal) ^< κ = κ) (hG : ∀ j, #(G j) ≤ κ) :
    ∃ (H : Type u) (gH : Group H) (mH : MetricSpace H),
      letI := gH
      letI := mH
      IsTopologicalGroup H ∧ #H ≤ κ ∧
      (∀ a x y : H, dist (a*x) (a*y) = dist x y) ∧
      (∀ a x y : H, dist (x*a) (y*a) = dist x y) ∧
      ∀ j, ∃ f : G j →* H, ∀ x y, dist (f x) (f y) = (Q j).d PUnit.unit x y := by
  let L := BallLanguage OneGaugeIndex.{u}
  let P := restrictedBalls Q hl
  let : L.Structure (restrictedGroup G) := ballStructure P.test
  have hI : #OneGaugeIndex.{u} < κ := Cardinal.mk_le_aleph0.trans_lt hκ
  obtain ⟨N, hsize, huniv⟩ := exists_elementarilyUniversal_model (L := L)
    (restrictedGroup G) hκ (ballLanguage_card_lt hκ hI) hpow
  let : Group N := groupOfBallModel P.test (M := N) N.is_model
  let B := ballSystemOfModel P (M := N) N.is_model
  have hinv : Invariant B := invariant_transfer P (invariant_product Q hl hr) N.is_model
  let i : OneGaugeIndex.{u} := PUnit.unit
  let : PseudoMetricSpace (finitePart B) :=
    inferInstanceAs (PseudoMetricSpace (GaugeSpace (gaugesOfBalls B) i))
  obtain ⟨H, gH, mH, ht, hs, hleft, hright, g, hg⟩ := separate (A := finitePart B)
    (gaugesOfBalls_left B i) (finitePart_right B hinv i)
  let : Group H := gH
  let : MetricSpace H := mH
  refine ⟨H, gH, mH, ht, hs.trans ((mk_subtype_le _).trans hsize), hleft, hright, ?_⟩
  intro j
  obtain ⟨f, hf⟩ := transfer_guest P hκ hI N huniv (restrictedGuest j) (hG j)
  have he : ∀ k q x, B.test k q (f x) ↔ (Q j).d k 1 x < (q : ℝ) := by
    intro k q x
    refine (hf k q x).trans ?_
    change restrictedLength Q k (restrictedGuest j x) < (q : ℝ) ↔ _
    rw [restrictedLength_guest]
  obtain ⟨e, hfit⟩ := finitePart_guest B f (Q j) (hl j) he
  exact ⟨g.comp e, fun x y => (hg (e x) (e y)).trans (hfit i x y)⟩

end
end InvariantsUniversality.OmittedGroup.Bi

#print axioms InvariantsUniversality.OmittedGroup.Bi.metric_templates
