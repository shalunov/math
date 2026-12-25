import BHBasic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The last homogeneous words lie in the two-sided annihilator. Taking their
span as kernel lets every generator deletion descend to the lower quotient. -/

open Cardinal
namespace Blocks
universe u
variable {k A : Type u} [Field k] [AddCommGroup A] [Module k A]
  {m : A →ₗ[k] A →ₗ[k] A} {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}

theorem word_snoc (m : A →ₗ[k] A →ₗ[k] A) (n : ℕ) (v : Fin (n+1) → A) (x : A) :
    word m (n+1) (Fin.snoc v x) = m (word m n v) x := by
  rw [word, Fin.init_snoc, Fin.snoc_last]

theorem assoc_prepend (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (n : ℕ) (v : Fin (n+1) → A) (y : A) :
    ∃ w, m y (word m n v) = word m (n+1) w := by
  induction n with
  | zero =>
    exact ⟨Fin.snoc (fun _ : Fin 1 => y) (v 0),
      (word_snoc m 0 (fun _ => y) (v 0)).symm⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih (Fin.init v)
    refine ⟨Fin.snoc u (v (Fin.last _)), ?_⟩
    rw [word_snoc, word, ← assoc, hu]

theorem ann_top (law : Width.Law lie m) (nil : ∀ v, word m (n+1) v = 0) :
    Ann m (TopLayer m n) := by
  have right (v : Fin (n+1) → A) (y : A) : m (word m n v) y = 0 :=
    (word_snoc m n v y).symm.trans (nil _)
  have left (v : Fin (n+1) → A) (y : A) : m y (word m n v) = 0 := by
    unfold Width.Law at law
    split at law
    · have h := law.1 (word m n v + y)
      simpa only [map_add, LinearMap.add_apply, law.1, right, zero_add, add_zero] using h
    · obtain ⟨w,hw⟩ := assoc_prepend law n v y
      exact hw.trans (nil w)
  intro x hx y
  refine Submodule.span_induction (p := fun z _ => m z y = 0 ∧ m y z = 0)
    ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨v, rfl⟩
    exact ⟨right v y, left v y⟩
  · rintro a b _ _ ⟨ha,ha'⟩ ⟨hb,hb'⟩
    simp [ha,ha',hb,hb']
  · rintro r a _ ⟨ha,ha'⟩
    simp [ha,ha']

noncomputable def quotMul (m : A →ₗ[k] A →ₗ[k] A) (U : Submodule k A)
    (ann : Ann m U) : (A ⧸ U) →ₗ[k] (A ⧸ U) →ₗ[k] (A ⧸ U) := by
  have left : U ≤ LinearMap.ker m := fun x hx =>
    LinearMap.mem_ker.mpr (LinearMap.ext fun y => (ann _ hx y).1)
  let l := U.liftQ m left
  have right : U ≤ LinearMap.ker l.flip := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro t
    obtain ⟨y, rfl⟩ := U.mkQ_surjective t
    exact (ann _ hx y).2
  exact (U.liftQ l.flip right).flip.compr₂ U.mkQ

theorem quotMul_mk (U : Submodule k A) (h : Ann m U) (x y : A) :
    U.mkQ (m x y) = quotMul m U h (U.mkQ x) (U.mkQ y) := rfl

theorem endo_top (f : A →ₗ[k] A) (hf : ∀ x y, f (m x y) = m (f x) (f y)) (n : ℕ) :
    TopLayer m n ≤ (TopLayer m n).comap f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,rfl⟩
  exact Submodule.subset_span (Set.mem_range.mpr ⟨f ∘ v, (map_word f hf n v).symm⟩ :
    f (word m n v) ∈ Set.range (word m n))

theorem quotient_deletions {J B : Type u} {g : J → A} {b : J → B}
    (del : Width.BlockDeletes m g b) (ha : Ann m (TopLayer m n)) :
    Width.BlockDeletes (quotMul m _ ha) ((TopLayer m n).mkQ ∘ g) b := by
  let U := TopLayer m n
  intro i
  obtain ⟨d,hd,kill,keep⟩ := del i
  let d' := U.mapQ U d (endo_top d hd n)
  refine ⟨d', ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := U.mkQ_surjective x
    obtain ⟨y,rfl⟩ := U.mkQ_surjective y
    exact congrArg U.mkQ (hd x y)
  · intro j hj
    change U.mkQ (d (g j)) = 0
    rw [kill j hj, map_zero]
  · intro j hj
    exact congrArg U.mkQ (keep j hj)

theorem top_quotient_word (ha : Ann m (TopLayer m n))
    (v : Fin (n+1) → A ⧸ TopLayer m n) :
    word (quotMul m _ ha) n v = 0 := by
  let U := TopLayer m n
  choose w hw using fun i => U.mkQ_surjective (v i)
  have he : U.mkQ ∘ w = v := funext hw
  rw [← he, ← map_word U.mkQ (quotMul_mk U ha), ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.subset_span (Set.mem_range_self w)

theorem member_of_singletons {μ : Cardinal.{u}} (hm : Models lie T m)
    (nil : ∀ v, word m (n+1) v = 0) (hμ : 1 ≤ μ) {J : Type u}
    (g : J → A) (gen : Width.AlgGenerates m g) (del : Width.BlockDeletes m g id) :
    Member lie T n μ m := by
  let U := TopLayer m n
  have ha : Ann m U := ann_top hm.1 nil
  exact ⟨hm, A ⧸ U, inferInstance, inferInstance, quotMul m U ha, U.mkQ,
    U.mkQ_surjective, quotMul_mk U ha, by rw [Submodule.ker_mkQ]; exact ha,
    top_quotient_word ha, J, J, U.mkQ ∘ g, id,
    generates_image gen U.mkQ (quotMul_mk U ha) U.mkQ_surjective,
    quotient_deletions del ha, fun i => by simpa using hμ⟩

end Blocks
