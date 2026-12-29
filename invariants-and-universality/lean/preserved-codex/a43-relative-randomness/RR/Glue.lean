import RR.Round
open Set MeasureTheory RR.Enum RR.Transport RR.Cube RR.Laws
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_cont)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.FiniteHead
open scoped Classical ENNReal
namespace RR.Extract
noncomputable section

def strip (r : Tape) (n : ℕ) : Tape := fun j => r (Nat.pair n j)
def tape (k : Tape → ℕ → ℕ) (r : Tape) : Tape := fun n =>
  strip r (n+1) (k (strip r 0) n)

theorem strip_preserves (n : ℕ) :
    MeasurePreserving (fun r => strip r n) fairHaar fairHaar :=
  Generators.preserves (Nat.pair n) (fun i => i.unpair.2) (fun j => by simp)

theorem tape_meas {k : Tape → ℕ → ℕ} (h : Measurable k) : Measurable (tape k) := by
  apply Measurable.of_eval
  intro n
  have u : Measurable (fun p : Tape × ℕ => strip p.1 (n+1) p.2) :=
    measurable_from_prod_countable_left (fun j => measurable_pi_apply (Nat.pair (n+1) j))
  exact u.comp (measurable_id.prodMk ((measurable_pi_apply n).comp
    (h.comp (strip_preserves 0).measurable)))

def replaceRow (n : ℕ) (r w : Tape) : Tape := fun i =>
  if i.unpair.1 = n+1 then w i.unpair.2 else r i

def glue (n : ℕ) (p : Tape × Tape) :=
  join (replaceRow n (split p.1).1 p.2,(split p.1).2)

theorem glue_preserves (n : ℕ) :
    MeasurePreserving (glue n) (fairHaar.prod fairHaar) fairHaar := by
  have b : Measurable (fun p : Tape × Tape => replaceRow n (split p.1).1 p.2) := by
    apply Measurable.of_eval
    intro i
    by_cases u : i.unpair.1 = n+1
    · simp only [replaceRow,u,ite_true]
      exact (measurable_pi_apply _).comp measurable_snd
    simp only [replaceRow,u,ite_false]
    exact (measurable_pi_apply _).comp (split_continuous.measurable.comp measurable_fst).fst
  have h : Measurable (glue n) := join_continuous.measurable.comp
    (b.prodMk (split_continuous.measurable.comp measurable_fst).snd)
  refine ⟨h,?_⟩
  apply finite_flip_probability_eq_fairHaar
  intro g _
  let h' := strip (split g).1 (n+1)
  have d := (rawXor_translate_cont g).measurable
  have f := (rawXor_translate_cont h').measurable
  have t : rawXor g ∘ glue n = glue n ∘ Prod.map (rawXor g) (rawXor h') := by
    funext ⟨r,w⟩
    apply (Function.LeftInverse.injective (show Function.LeftInverse join split from join_split))
    have e (a b : Tape) :
        split (rawXor a b) = (rawXor (split a).1 (split b).1,rawXor (split a).2 (split b).2) := rfl
    simp only [Function.comp_apply,glue,e,split_join,Prod.map_apply,Prod.mk.injEq,and_true]
    funext i
    by_cases u : i.unpair.1 = n+1
    · have l : Nat.pair (n+1) i.unpair.2 = i := by rw [← u,Nat.pair_unpair]
      simp [replaceRow,rawXor,h',strip,u,l]
    simp [replaceRow,rawXor,u]
  have A (g : Tape) : fairHaar.map (rawXor g) = fairHaar := InvariantsUniversality.JPCube.fairHaar_translate _
  rw [Measure.map_map d h,t,← Measure.map_map h (d.prodMap f),
      ← Measure.map_prod_map _ _ d f,A,A]

theorem strip_replace (n : ℕ) (r w : Tape) (i : ℕ) :
    strip (replaceRow n r w) i = if i = n+1 then w else strip r i := by
  funext j
  by_cases t : i = n+1 <;> simp [strip,replaceRow,t]

theorem past (k : Tape → ℕ → ℕ) (n : ℕ) (r w : Tape) (i : ℕ) (l : i < n) :
    tape k (replaceRow n r w) i = tape k r i := by
  simp only [tape,strip_replace,ite_eq_right (by omega : i+1 ≠ n+1),ite_eq_right (by omega : 0 ≠ n+1)]

theorem now (k : Tape → ℕ → ℕ) (n : ℕ) (r w : Tape) :
    tape k (replaceRow n r w) n = w (k (strip r 0) n) := by
  simp [tape,strip_replace]

theorem read_tape (z : Point) {k : Tape → ℕ → ℕ} {F : Record → Record}
    (f : Operator F) (g : ∀ᵐ t ∂fairHaar, F (columns (cuts z) (graph t)) = Round.indexed (k t)) :
    ∃ H, Operator H ∧ ∀ᵐ r ∂fairHaar, H (columns (cuts z) (graph r)) = graph (tape k r) := by
  let D := fun X : Record => {i : ℕ | Nat.pair 1 (Nat.pair (Nat.pair 0 i.unpair.1) i.unpair.2) ∈ X}
  have u : Operator D := test_mem fun _ => .pair (.const 1) (.pair (.pair (.const 0) .left) .right)
  let G := fun X => F (columns (Universal.proj 0 X) (D X))
  have v : Operator G := f.comp (Universal.columns_op (Universal.proj_op _) u)
  let P := fun X (p : ℕ) => ∃ j, Nat.pair p.unpair.1 j ∈ G X ∧
    Nat.pair 1 (Nat.pair (Nat.pair (p.unpair.1+1) j) p.unpair.2) ∈ X
  have t : Test P := by
    unfold P
    apply test_ex
    have a : Test (fun X i => i ∈ G X) := v
    exact (a.sub fun _ => .pair (projL .left) .right).and
      (test_mem fun _ => .pair (.const 1) (.pair
        (.pair (.sum (projL .left) (.const 1)) .right) (projR .left)))
  refine ⟨_,t,?_⟩
  filter_upwards [(strip_preserves 0).quasiMeasurePreserving.ae g] with r l
  have a : D (columns (cuts z) (graph r)) = graph (strip r 0) := by
    ext i; simp [D,graph,tapeNat,strip]
  ext p
  simp only [Set.mem_ofPred_eq,P,G,a,Universal.left,l,Round.indexed,Nat.unpair_pair,col_one,graph_pair,
    exists_eq_left]
  rfl
end
end RR.Extract
