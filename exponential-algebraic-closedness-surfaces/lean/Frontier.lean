module
public import ParentCount
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {n k : ℕ} {V : Set (Point n)} {A : Rows k n}

def ParentFailure : Prop :=
  ∃ n k, ∃ V : Set (Point n), ∃ A : Rows k n, Surface V ∧ Minimal V A ∧ Cylinder V A ∧
    AddDim (imageClosure V A) 1 ∧ Hit (imageClosure V A) ∧
    ¬Served (imageClosure V A) (Liftable V A) ∧
    ∀ f, Principal (imageClosure V A) (Liftable V A) f →
      ClosedG (exceptional (imageClosure V A) f) ∧
      ¬ AtLeast (exceptional (imageClosure V A) f) coords k ∧
      Abundant (imageClosure V A) (Excluded (Liftable V A) f) ∧
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (q : (Point k → ℂ) →ₐ[ℂ] K)
        (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T1Space X)
        (_ : ConnectedSpace X) (M : FunctionCurve X (functionField q) (addValue q))
        (F G : fiberRing q), Collision (imageClosure V A) f q M F G ∧
        noCharacter (q := q) F ∧
        ∃ i ∈ F.support, ∃ m : ℕ, 0 < m ∧
          ¬ quarterBound (q := q) (exceptional (imageClosure V A) f) F i m

theorem parent_failure (s : Surface V) (m : Minimal V A) (c : Cylinder V A)
    (hc : AddDim (imageClosure V A) 1) (h : ¬Served (imageClosure V A) (Liftable V A)) :
    ParentFailure := by
  obtain ⟨hv,hf⟩ := tight_projection s.1 m.1.1
  refine ⟨n,k,V,A,s,m,c,hc,tight_base s.1 m.1.1 hc,h,fun f hp => ?_⟩
  apply with_generic hv.2.1
  intro K _ _ _ q hq
  obtain ⟨cl,drop⟩ := exceptional_drop hv.1 hf hq hp
  refine ⟨cl,drop,abundant_of_all (curve_model hv hf hc) (excluded_all hp h),?_⟩
  obtain ⟨F,hF,he⟩ := generic_equation hq hf hc
  obtain ⟨X,t,h₁,h₂,h₃,⟨M⟩⟩ := uniformize_of_plane plane_model (addValue q)
    (coordinates_generate q) (degree_one hq hc)
  obtain ⟨G,hG⟩ := failed_open hv hq hp h M hF he
  exact ⟨K,inferInstance,inferInstance,q,X,t,h₁,h₂,h₃,M,F,G,hG,
    avoid_character hv.1 hv.2.2.1 hq he,hG.violates hv.1⟩

def SurfaceFailure : Prop :=
  ∃ n, 0 < n ∧ ∃ V : Set (Point n), Surface V ∧
    ∃ R, Request V R ∧ ¬Served V R ∧ ∃ f, Principal V R f ∧ Outstanding V R f

/-- A complete inventory of the remaining cases for result (i).
Each failure still refers to the original lift request. -/
theorem resultI_failure_iff : ¬ Target ↔ ParentFailure ∨ SurfaceFailure := by
  constructor
  · intro h
    obtain ⟨n,hn,V,hv,hf,R,req,hno,f,hpr,hout⟩ := remaining h
    by_cases hd : AddDim V 2
    · exact Or.inr ⟨n,hn,V,⟨hv,hf,hd⟩,R,req,hno,f,hpr,hout⟩
    have e : AddDim V 1 := by
      cases hout with
      | parent_curve hc _ _ => exact hc
      | specialization hc => exact (hd hc).elim
      | scaling hc => exact (hd hc).elim
    cases req with
    | root =>
      obtain ⟨x,hx⟩ := curve_hit hn hv e.2
      exact (hno ⟨x,hx,trivial⟩).elim
    | parent s m c => exact Or.inl (parent_failure s m c e hno)
  · rintro (⟨n,k,V,A,s,m,c,e,_,h,_⟩|⟨n,hn,V,s,R,req,hno,_⟩) ht
    · exact h (serve_from_target ht m.1.1.1 (tight_projection s.1 m.1.1).1
        (branch_small (.curve e)) (.parent s m c))
    · exact hno (serve_from_target ht hn s.1 s.2.2.2 req)

end EAC.ResultI
end
