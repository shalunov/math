module
public import PathAlternative
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count

variable {n k : ℕ} {V : Set (Point n)} {A : Rows k n}
    {f : (Coord k → ℂ) → ℂ} {K : Type} [Field K] [Algebra ℂ K]
    {q : (Point k → ℂ) →ₐ[ℂ] K} {F : fiberRing q} {m : ℕ}

def Evidence (E : Set (Point k)) (D : Display (q := q) F) (P : Pattern (ExpIndex k)) (m : ℕ) :=
  D.live E P ∧ LogRelation (D.incidence E P) ∧ ¬D.Few E P m ∧
    Overflow (D.incidence E P) (12*m) ∧
    (¬ ProjectedPath (D.incidence E P) (12*m) ∨ HasArc (D.incidence E P))

/-- Contrapositive at the original parent, including the same exceptional locus,
projection, height exponent and generic equation as in the initial diagnostic. -/
theorem gap5 (s : Surface V) (l : Minimal V A)
    (hc : AddDim (imageClosure V A) 1) (pr : Principal (imageClosure V A) (Liftable V A) f)
    (hq : Generic (imageClosure V A) q) (hp : Prime F)
    (he : ∀ H, fiberEval q H = 0 ↔ F ∣ H) (hm : 0 < m) {i : ExpIndex k}
    (h : ¬quarterBound (q := q) (exceptional (imageClosure V A) f) F i m) :
    ClosedG (exceptional (imageClosure V A) f) ∧
    ¬ AtLeast (exceptional (imageClosure V A) f) coords k ∧
    ∀ D : Display (q := q) F, ∃ P, Evidence (exceptional (imageClosure V A) f) D P m := by
  obtain ⟨hv,hfold⟩ := tight_projection s.1 l.1.1
  obtain ⟨hclosed,hdim⟩ := exceptional_drop hv.1 hfold hq pr
  have hchar := avoid_character hv.1 hv.2.2.1 hq he
  refine ⟨hclosed,hdim,fun D => ?_⟩
  obtain ⟨P,hl,hf⟩ := only_periods hq hc hv.2.2.1 (fun _ he => he.1) hp
    ((he F).mpr dvd_rfl) hchar h D
  have ho := D.overflow hm hf
  exact ⟨P,hl,D.log_relation hclosed P,hf,ho,ho.alternative⟩

def PeriodFailure : Prop :=
  ∃ n k, ∃ V : Set (Point n), ∃ A : Rows k n,
    Surface V ∧ Minimal V A ∧ Cylinder V A ∧ AddDim (imageClosure V A) 1 ∧
    Hit (imageClosure V A) ∧ ¬Served (imageClosure V A) (Liftable V A) ∧
    ∀ f, Principal (imageClosure V A) (Liftable V A) f →
      ClosedG (exceptional (imageClosure V A) f) ∧ ¬AtLeast (exceptional (imageClosure V A) f) coords k ∧
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (q : (Point k → ℂ) →ₐ[ℂ] K) (F : fiberRing q),
        Generic (imageClosure V A) q ∧ Prime F ∧ (∀ H, fiberEval q H = 0 ↔ F ∣ H) ∧
        noCharacter (q := q) F ∧
        ∃ i ∈ F.support, ∃ m : ℕ, 0 < m ∧
          ¬quarterBound (q := q) (exceptional (imageClosure V A) f) F i m ∧
          ∃ D : Display (q := q) F, ∃ P, Evidence (exceptional (imageClosure V A) f) D P m

theorem parent_iff : ParentFailure ↔ PeriodFailure := by
  constructor
  · rintro ⟨n,k,V,A,s,l,c,hc,hit,hno,h⟩
    refine ⟨n,k,V,A,s,l,c,hc,hit,hno,fun f pr => ?_⟩
    obtain ⟨_,_,_,K,field,alg,q,X,t,cp,t1,cn,M,F,G,col,hchar,i,hi,m,hm,hq⟩ := h f pr
    obtain ⟨cl,hd,hh⟩ := gap5 s l hc pr col.gen col.prime col.equations hm hq
    obtain ⟨D⟩ := display q F
    exact ⟨cl,hd,K,field,alg,q,F,col.gen,col.prime,col.equations,hchar,i,hi,m,hm,hq,D,hh D⟩
  · rintro ⟨_,_,_,_,s,l,c,hc,_,hno,_⟩
    exact parent_failure s l c hc hno

/-- An inventory of outstanding obstructions for precisely Target. -/
theorem resultI_failure_iff : ¬ Target ↔ PeriodFailure ∨ SurfaceFailure := by
  rw [EAC.ResultI.resultI_failure_iff,parent_iff]

end EAC.ResultI.Count
end
