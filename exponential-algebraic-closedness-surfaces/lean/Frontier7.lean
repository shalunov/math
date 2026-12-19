module
public import GermPoint
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP

variable {J : Type} {n k : ℕ}

variable {V : Set (Point n)} {A : Rows k n}
    {f : (Coord k → ℂ) → ℂ} {K : Type} [Field K] [Algebra ℂ K]
    {q : (Point k → ℂ) →ₐ[ℂ] K} {F : fiberRing q} {m : ℕ}

def ActualObstruction (E : Set (Point k)) (D : Display (q := q) F)
    (P : Pattern (ExpIndex k)) (m : ℕ) :=
  (Form false (pointVars k) (D.star E P) ∧ (∀ p, D.star E P p → Torus p.2) ∧
      ¬RawCells (D.star E P)) ∨ ∃ p ≤ k, GeometryFault k (heightExponent k (12*m)) p

/-- The path comes with definable lifts and a particular character varying as a
right germ. The only other cases are failures of the stated geometric inputs. -/
theorem path_or_geometry {E : Set (Point k)} (hc : ClosedG E) (D : Display (q := q) F)
    (P : Pattern (ExpIndex k)) (ho : Overflow (D.incidence E P) (12*m)) :
    (HasArc (D.incidence E P) ∧ WitnessArc D P E) ∨ ActualObstruction E D P m := by
  obtain ⟨hG,ht⟩ := algebraic_star hc D P
  by_cases hw : RawCells (D.star E P)
  · obtain ⟨_,B,hh,hLive,hcov⟩ := raw_strips P D ht hw
    rcases extraction_cases hcov ho with ⟨i,hmove⟩|hg
    · exact Or.inl (select_pair (from_motion D P (B i) (hh i) (hLive i) hmove))
    exact Or.inr (Or.inr hg)
  exact Or.inr (Or.inl ⟨hG,ht,hw⟩)

def Test (E : Set (Point k)) (D : Display (q := q) F) (P : Pattern (ExpIndex k)) (m : ℕ) :=
  D.live E P ∧ LogRelation (D.incidence E P) ∧ ¬D.Few E P m ∧
    Overflow (D.incidence E P) (12*m) ∧
    ((HasArc (D.incidence E P) ∧ WitnessArc D P E) ∨ ActualObstruction E D P m)

/-- Application to exactly the principal exceptional set of the parent.
No path principle or cell theorem is supplied as an argument. -/
theorem at_parent (s : Surface V) (l : Minimal V A)
    (hc : AddDim (imageClosure V A) 1) (pr : Principal (imageClosure V A) (Liftable V A) f)
    (hq : Generic (imageClosure V A) q) (hp : Prime F)
    (he : ∀ H, fiberEval q H = 0 ↔ F ∣ H) (hm : 0 < m) {i : ExpIndex k}
    (h : ¬quarterBound (q := q) (exceptional (imageClosure V A) f) F i m) :
    ClosedG (exceptional (imageClosure V A) f) ∧
    ¬ AtLeast (exceptional (imageClosure V A) f) coords k ∧
    ∀ D : Display (q := q) F, ∃ P, Test (exceptional (imageClosure V A) f) D P m := by
  obtain ⟨hc',hd,hh⟩ := gap5 s l hc pr hq hp he hm h
  refine ⟨hc',hd,fun D => ?_⟩
  obtain ⟨P,hl,hr,hf,ho,_⟩ := hh D
  exact ⟨P,hl,hr,hf,ho,path_or_geometry hc' D P ho⟩

def Parent : Prop :=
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
          ∃ D : Display (q := q) F, ∃ P, Test (exceptional (imageClosure V A) f) D P m

theorem parent_equiv : PeriodFailure ↔ Parent := by
  constructor
  · rintro ⟨n,k,V,A,s,l,c,hc,hit,hno,h⟩
    refine ⟨n,k,V,A,s,l,c,hc,hit,hno,fun f pr => ?_⟩
    obtain ⟨_,_,K,field,alg,q,F,hq,hp,he,hn,i,hi,m,hm,hf,D,_⟩ := h f pr
    obtain ⟨hcl,hd,ht⟩ := at_parent s l hc pr hq hp he hm hf
    exact ⟨hcl,hd,K,field,alg,q,F,hq,hp,he,hn,i,hi,m,hm,hf,D,ht D⟩
  · rintro ⟨_,_,_,_,s,l,c,hc,_,hno,_⟩
    exact parent_iff.mp (parent_failure s l c hc hno)

theorem resultI_failure_iff : ¬ Target ↔ Parent ∨ SurfaceFailure := by
  rw [EAC.ResultI.Count.resultI_failure_iff,parent_equiv]

end EAC.ResultI.Count.HP
end
