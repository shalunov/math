import IU15124Origin
import IU15124FiberCount
import IU15124NoOrder

/-! §15.12.4. The pp-elimination step for these affine module reducts.
We work directly with the interpretations of the affine equations, their
finite conjunctions and their projections. All of these relations are
closed under the ternary difference operation. The finite lists of tests
have lengths independent of the model and of the chosen origin. -/

open FirstOrder
namespace InvariantsUniversality.ResidualDetector.AtomicTest
universe u v
noncomputable section

variable {σ : Signature.{v}} {M : Type u} [AlgebraOf σ M] [AddCommGroup M]
variable {V : Type} {n k : ℕ}

def AffineOps (σ : Signature.{v}) (M : Type u) [AlgebraOf σ M] [AddCommGroup M] :=
  ∀ p : σ.Op, ∃ (c : M) (t : Fin (σ.arity p) → M →+ M),
    ∀ x : Fin (σ.arity p) → M, AlgebraOf.eval p x = c + ∑ i, t i (x i)

theorem affine_term (ha : AffineOps σ M) (t : σ.actualFirstOrderLanguage.Term V)
    (a b c : V → M) :
    t.realize (a-b+c) = t.realize a - t.realize b + t.realize c := by
  induction t with
  | var => rfl
  | func o ts ih =>
    let arg (x : V → M) (j : Fin (σ.arity o.val)) := (ts (Fin.cast o.property j)).realize x
    change AlgebraOf.eval o.val (arg (a-b+c)) =
      AlgebraOf.eval o.val (arg a) - AlgebraOf.eval o.val (arg b) + AlgebraOf.eval o.val (arg c)
    obtain ⟨z,f,hf⟩ := ha o.val
    have h (j : Fin (σ.arity o.val)) :
        f j (arg (a-b+c) j) = f j (arg a j) - f j (arg b j) + f j (arg c j) := by
      unfold arg
      rw [ih, map_add, map_sub]
    simp only [hf, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
    rw [← add_assoc, add_comm z, add_assoc]

/-- Truth of a formula factors through k positive primitive tests.
The closure condition is all the coset information needed downstream. -/
def Coded (M : Type u) [AlgebraOf σ M] [AddCommGroup M]
    (φ : σ.actualFirstOrderLanguage.BoundedFormula V n) (k : ℕ) : Prop :=
  ∃ R : Fin k → (V → M) → (Fin n → M) → Prop,
    (∀ i a b c x y z, R i a x → R i b y → R i c z → R i (a-b+c) (x-y+z)) ∧
    (∀ a b x y, (∀ i, R i a x ↔ R i b y) → (φ.Realize a x ↔ φ.Realize b y))

private theorem snoc_diff (x y z : Fin n → M) (a b c : M) :
    Fin.snoc (α:=fun _ : Fin (n+1) => M) x a - Fin.snoc (α:=fun _ : Fin (n+1) => M) y b + Fin.snoc (α:=fun _ : Fin (n+1) => M) z c = Fin.snoc (α:=fun _ : Fin (n+1) => M) (x-y+z) (a-b+c) := by
  funext i
  cases i using Fin.lastCases <;> simp

private theorem code_all
    (hf : ∀ s : Finset M, ∃ H : AddSubgroup M, Finite H ∧ ∀ x ∈ s, x ∈ H)
    (φ : σ.actualFirstOrderLanguage.BoundedFormula V (n+1)) (hc : Coded M φ k) :
    Coded M φ.all (Fintype.card (Set (Fin k))) := by
  classical
  obtain ⟨R,closed,read⟩ := hc
  let e := Fintype.equivFin (Set (Fin k))
  let P (a : V → M) (x : Fin n → M) (i : Fin k) (z : M) := R i a (Fin.snoc x z)
  let Q (i : Fin (Fintype.card (Set (Fin k)))) (a : V → M) (x : Fin n → M) :=
    ∃ z : M, ∀ j ∈ e.symm i, P a x j z
  have shift (a b : V → M) (x y : Fin n → M) (i : Fin k) (s t u : M)
      (hs : P a x i s) (ht : P a x i t) (hu : P b y i u) : P b y i (s-t+u) := by
    have h := closed i a a b _ _ _ hs ht hu
    rw [snoc_diff, sub_self, sub_self, zero_add,zero_add] at h
    exact h
  have transfer (a b : V → M) (x y : Fin n → M)
      (he : ∀ i, Q i a x ↔ Q i b y) (h : φ.all.Realize a x) : φ.all.Realize b y := by
    intro z
    have hs (S : Set (Fin k)) :
        (∃ w, ∀ j ∈ S, P b y j w) ↔ (∃ w, ∀ j ∈ S, P a x j w) := by
      simpa only [Q,e.symm_apply_apply] using (he (e S)).symm
    obtain ⟨w,hw⟩ := match_fiber hf (P b y) (P a x) (shift b a y x) (shift a b x y) hs z
    exact (read b a (Fin.snoc y z) (Fin.snoc x w) hw).mpr (h w)
  refine ⟨Q,?_,fun a b x y he =>
    ⟨transfer a b x y he,transfer b a y x (fun i => (he i).symm)⟩⟩
  rintro i a b c x y z ⟨s,hs⟩ ⟨t,ht⟩ ⟨u,hu⟩
  refine ⟨s-t+u, fun j hj => ?_⟩
  have hc := closed j a b c _ _ _ (hs j hj) (ht j hj) (hu j hj)
  rw [snoc_diff] at hc
  exact hc

/-- The finite tests are computed by pp-elimination. In the universal
step take the projection of every subfamily of positive tests. Agreement
on these projections gives full fiber matching, including negatives. -/
theorem affine_pp_elimination (φ : σ.actualFirstOrderLanguage.BoundedFormula V n) :
    ∃ k, ∀ (D : Type u) [AlgebraOf σ D] [AddCommGroup D],
      (∀ s : Finset D, ∃ H : AddSubgroup D, Finite H ∧ ∀ x ∈ s, x ∈ H) →
      AffineOps σ D → Coded D φ k := by
  classical
  induction φ with
  | falsum =>
    exact ⟨0,fun _ _ _ _ _ => ⟨fun _ _ _ => False,fun _ _ _ _ _ _ _ h => h.elim,
      fun _ _ _ _ _ => Iff.rfl⟩⟩
  | equal t r =>
    refine ⟨1,?_⟩
    intro D _ _ _ ha
    let P := fun (a : V → D) x => t.realize (Sum.elim a x) = r.realize (Sum.elim a x)
    refine ⟨fun _ => P,?_,fun _ _ _ _ h => h 0⟩
    intro _ a b c x y z hs ht hu
    have he : Sum.elim (a-b+c) (x-y+z) =
        Sum.elim a x - Sum.elim b y + Sum.elim c z :=
      funext fun i => by cases i <;> rfl
    unfold P at *
    rw [he, affine_term ha t, affine_term ha r,hs,ht,hu]
  | rel R _ => exact Empty.elim R
  | imp φ ψ hφ hψ =>
    obtain ⟨k,hk⟩ := hφ
    obtain ⟨l,hl⟩ := hψ
    let e := Fintype.equivFin (Fin k ⊕ Fin l)
    refine ⟨Fintype.card (Fin k ⊕ Fin l),?_⟩
    intro D _ _ hf ha
    obtain ⟨P,hP,rP⟩ := hk D hf ha
    obtain ⟨Q,hQ,rQ⟩ := hl D hf ha
    refine ⟨fun i => Sum.elim P Q (e.symm i),?_,?_⟩
    · intro i
      dsimp only
      cases e.symm i with
      | inl j => exact hP j
      | inr j => exact hQ j
    · intro a b x y h
      exact imp_congr (rP a b x y fun i => by simpa using h (e (.inl i)))
        (rQ a b x y fun i => by simpa using h (e (.inr i)))
  | all φ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨Fintype.card (Set (Fin k)),fun D _ _ hf ha => code_all hf φ (hk D hf ha)⟩

/-- A uniform order bound for each formula of the original reduct.
It works simultaneously in every such module and for all choices of
the translations supplied by the affine representation. -/
theorem affine_no_order {X Y : Type} (φ : σ.actualFirstOrderLanguage.Formula (X ⊕ Y)) :
    ∃ n : ℕ, 0 < n ∧ ∀ (D : Type u) [AlgebraOf σ D] [AddCommGroup D],
      (∀ s : Finset D, ∃ H : AddSubgroup D, Finite H ∧ ∀ x ∈ s, x ∈ H) →
      AffineOps σ D → ∀ (x : Fin n → X → D) (y : Fin n → Y → D),
      (∀ i j, φ.Realize (Sum.elim (x i) (y j)) ↔ i < j) → False := by
  obtain ⟨k,hk⟩ := affine_pp_elimination.{u,v} φ
  obtain ⟨n,hn⟩ := no_order_bound k
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro D _ _ hf ha x y h
  obtain ⟨R,closed,read⟩ := hk D hf ha
  let pair (a b : Fin n) := Sum.elim (x a.castSucc) (y b.castSucc)
  let z : Fin 0 → D := default
  have hlt (a b : Fin n) : φ.Realize (pair a b) ↔ a < b :=
    (h a.castSucc b.castSucc).trans Fin.castSucc_lt_castSucc_iff
  refine hn (fun i a b => R i (pair a b) z) ?_ ?_
  · intro i a b c d hac hbc hbd
    have he : pair a c - pair b c + pair b d = pair a d := by
      funext j
      cases j <;> simp [pair]
    have hr := closed i _ _ _ z z z hac hbc hbd
    rw [he, sub_self, zero_add] at hr
    exact hr
  · intro a b c d he
    exact (hlt a b).symm.trans ((read _ _ z z he).trans (hlt c d))

#print axioms affine_term
#print axioms snoc_diff
#print axioms code_all
#print axioms affine_pp_elimination
#print axioms affine_no_order
end
end InvariantsUniversality.ResidualDetector.AtomicTest
