import F223Family
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}

variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}
open IU223FO.Project

/-- The entire conditional-free family statement established so far.
Every gap is witnessed at an actual translated site. -/
theorem family_progress (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    (a : M.obj) (f : IU223FO.Family M I J H) :
    ∃ S₀ K, Factors M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧
      Least M I J a H S₀ ∧ Computed M I J a H S₀ K ∧
      (∀ j, M.mem j J → ∃ g, IU222FO.Lists M g (fun x => C M I a (read M H j) (degree x))) ∧
      Typical M I (fun r => Domain M I J a H S₀ K r ∧
        (∀ j, M.mem j J → (Overlap M S₀ (single M j) ↔ Common M I a H (single M j) r)) ∧
        ∀ U, M.sub U J → (∃ j, M.mem j U) →
          (Overlap M K U → Common M I a H U r) ∧
          (Common M I a H U r → Overlap M S₀ U) ∧
          (∀ i, Shared M S₀ U i → ¬Common M I a H U r →
            ∃ j, M.mem j U ∧ AtSite M I a (read M H j) i)) ∧
      (∀ I' b H' S' K', CountableIn M I' → IU223FO.Family M I' J H' →
        Typical M I' (Domain M I' J b H' S' K') → law M I J a H = law M I' J b H' →
        ∀ U, M.sub U J → (∃ j, M.mem j U) → Overlap M S₀ U → ¬Overlap M S' U →
          Defect M I a H S₀ U) ∧
      (∀ j k, M.mem j J → M.mem k J →
        (Disjoint M (read M S₀ j) (read M S₀ k) → PairLaw M I a (read M H j) (read M H k)) ∧
        (PairLaw M I a (read M H j) (read M H k) →
          Disjoint M (read M K j) (read M K k) ∧
          Typical M I (fun r => ¬Common M I a H (M.pair j k) r) ∧
          (Disjoint M (read M S₀ j) (read M S₀ k) ∨ PairDefect M I a H S₀ j k)) ∧
        ∀ L R B T p e, Matches M I a (read M H j) L R → Matches M I a (read M H k) B T →
          Emb M L p → Emb M B e →
          (PairWith M I a (read M H j) (read M H k) L R B T p e ↔
            PairLaw M I a (read M H j) (read M H k))) ∧
      (Apart M J S₀ → Pairwise M I J a H ∧ Samples M I J a H) ∧
      (Pairwise M I J a H →
        (Apart M J S₀ ∧ Samples M I J a H) ∨
          ∃ j k, M.mem j J ∧ M.mem k J ∧ j ≠ k ∧ PairDefect M I a H S₀ j k) ∧
      ((K = S₀ ∧ Supports M I J a H S₀ ∧ IU223FO.Path.Conclusion M I J a H S₀) ∨
        (¬FiniteSlices M ∧ ∃ j i, M.mem j J ∧ M.mem i (read M S₀ j) ∧
          AtSite M I a (read M H j) i)) := by
  obtain ⟨S₀,K,s,h,l,b,d,r,p,_,g,t⟩ := common_lower_progress ad c q a f
  have z : Typical M I (Domain M I J a H S₀ K) := r.imp fun _ _ u => u.1
  refine ⟨S₀,K,s,h,l,b,d,r.imp (fun _ _ u => ⟨u.1,u.2.2.1,fun _ => simultaneous_bounds ad c f s b u.1⟩),
    fun _ _ _ _ _ c' f' w e _ => law_bounds ad c c' f f' s b z w e,?_,g,joint_bounds ad c f s b z,?_⟩
  · intro j k hj hk
    obtain ⟨a,u,t⟩ := p j k hj hk
    exact ⟨a,fun v => ⟨(u v).1,(u v).2,pair_bounds ad c f s b z hj hk v⟩,t⟩
  rcases t with u|⟨j,i,v,w,n⟩
  · exact .inl u
  exact .inr ⟨fun sl => no_one_of_slices sl (residual_one c n),j,i,v,w,site ad n⟩

/-- Same-model receiving edge. The producer's type is exactly the old
FiniteSlices over the original internal law. Its conditional alternative
can already be consumed, preserving both branches. -/
theorem producer_join (M : Model.{u}) (ad : AD M) :
    (FiniteSlices M ∧ Unordered M ∧ Singleton M ∧ Whole M) ∨
    (¬FiniteSlices M ∧
      (Whole M ∨ ∃ Y x, Hard (M:=M) Y x) ∧
      ∃ (x : Real M) (n : N M) (G : M.obj) (C E : Real M), Obstruction x n G C E ∧
        (∀ k, ∃ m, ∀ w, Level m w → Thin (Seen G E n w) k) ∧
        ∀ P, Region M P → ConullOn (Orbit x (Residue P G x E n))) := by
  by_cases h : FiniteSlices M
  · have q := fair_facts_of_ad M ad
    have g : ∀ I, CountableIn M I → CaptureFor M I :=
      fun _ c => IU223FO.Lists.capture_of_ad ad c
    exact .inl ⟨h,unordered_conditional M q h g,singleton_conditional M q h g,
      whole_from_finite_slices M ad h⟩
  exact .inr ⟨h,(anchored_alternative M ad).imp_right And.right,
    (support_or_residue M ad).resolve_left (fun t => h t.1)⟩

end IU223FO.Fixed
