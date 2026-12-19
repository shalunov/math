module
public import Parallel8
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local

variable {n k w : ℕ}

theorem charts_zero_iff (hn : 0 < n) : Parametrizes n w 0 ↔ Unary :=
  ⟨unary_of_charts hn,zero_of_unary⟩

/-- Only scalar uniform finiteness and positive-dimensional geometry remain
in the counting step. The second alternative records a specific dimension. -/
def Gap (n w : ℕ) :=
  (¬Unary ∧ ¬Parametrizes n w 0) ∨
    ∃ p ≤ n, 0 < p ∧ (¬Parametrizes n w p ∨ ¬NashCover p (carriers n p (side p w)))

variable {V : Set (Point n)} {A : Rows k n}
    {f : (Coord k → ℂ) → ℂ} {K : Type} [Field K] [Algebra ℂ K]
    {q : (Point k → ℂ) →ₐ[ℂ] K} {F : fiberRing q} {m : ℕ}
    {E : Set (Point k)} {D : Display (q := q) F} {P : Pattern (ExpIndex k)}

theorem reduce_obstruction (hk : 0 < k) (h : ActualObstruction E D P m) :
    Gap k (heightExponent k (12*m)) := by
  let w := heightExponent k (12*m)
  by_cases z : Parametrizes k w 0
  · have u : Unary := (charts_zero_iff hk).mp z
    rcases h with ⟨hG,ht,hn⟩|⟨p,hle,hp⟩
    · exact (hn (witness_cells_of_unary u hG ht)).elim
    right
    rcases hp with ⟨A,hA,hd,_,hno⟩|⟨hB,hd,hno⟩|⟨_,_,ha,_,hb,hr,hno⟩
    · cases p with
      | zero => exact (hno (z A hA hd)).elim
      | succ p => exact ⟨_,hle,Nat.succ_pos p,.inl (fun g => hno (g A hA hd))⟩
    · cases p with
      | zero => exact (hno (nash_zero u hB hd)).elim
      | succ p => exact ⟨_,hle,Nat.succ_pos p,.inr hno⟩
    exact (hno (open_cut u ha hb hr)).elim
  exact .inl ⟨fun u => z ((charts_zero_iff hk).mpr u),z⟩

theorem projected_path_cases (hk : 0 < k) (hc : ClosedG E)
    (ho : Overflow (D.incidence E P) (12*m)) :
    (HasArc (D.incidence E P) ∧ WitnessArc D P E) ∨ Gap k (heightExponent k (12*m)) :=
  (path_or_geometry hc D P ho).imp_right (reduce_obstruction hk)

/-- Rank one contradicts additive dimension two already in the
joint coordinates of the parent. This also covers equality projections. -/
theorem parent_rank (s : Surface V) (l : Minimal V A) : 2 ≤ k := by
  by_contra h
  have hk := l.1.1.1
  obtain ⟨i,hi⟩ := s.2.2.1
  apply l.1.2
  rw [show k+1 = 2 by omega]
  exact ⟨⟨fun j => Sum.inl (i j),fun _ _ e => i.injective (Sum.inl.inj e)⟩,hi⟩

def PositiveGap (n w : ℕ) :=
  ∃ p ≤ n, 0 < p ∧ (¬Parametrizes n w p ∨ ¬NashCover p (carriers n p (side p w)))

/-- No separate witness, scalar, dimension-zero, or relative-cut alternative. -/
theorem parent_path_cases (s : Surface V) (l : Minimal V A) (hc : ClosedG E)
    (ho : Overflow (D.incidence E P) (12*m)) :
    (HasArc (D.incidence E P) ∧ WitnessArc D P E) ∨ PositiveGap k (heightExponent k (12*m)) := by
  have hk := parent_rank s l
  apply (projected_path_cases (D := D) (P := P) l.1.1.1 hc ho).imp_right
  rintro (⟨hu,_⟩|h)
  · exact ⟨1,by omega,Nat.zero_lt_one,.inl (fun h => hu (unary_of_one hk h))⟩
  exact h

def ParentTest (E : Set (Point k)) (D : Display (q := q) F)
    (P : Pattern (ExpIndex k)) (m : ℕ) :=
  D.live E P ∧ LogRelation (D.incidence E P) ∧ ¬D.Few E P m ∧
    Overflow (D.incidence E P) (12*m) ∧
    ((HasArc (D.incidence E P) ∧ WitnessArc D P E) ∨ PositiveGap k (heightExponent k (12*m)))

theorem at_parent8 (s : Surface V) (l : Minimal V A)
    (hc : AddDim (imageClosure V A) 1) (pr : Principal (imageClosure V A) (Liftable V A) f)
    (hq : Generic (imageClosure V A) q) (hp : Prime F)
    (he : ∀ H, fiberEval q H = 0 ↔ F ∣ H) (hm : 0 < m) {i : ExpIndex k}
    (h : ¬quarterBound (q := q) (exceptional (imageClosure V A) f) F i m) :
    ClosedG (exceptional (imageClosure V A) f) ∧
    ¬ AtLeast (exceptional (imageClosure V A) f) coords k ∧
    ∀ D : Display (q := q) F, ∃ P, ParentTest (exceptional (imageClosure V A) f) D P m := by
  obtain ⟨hc',hd,hh⟩ := gap5 s l hc pr hq hp he hm h
  refine ⟨hc',hd,fun D => ?_⟩
  obtain ⟨P,hl,hr,hf,ho,_⟩ := hh D
  exact ⟨P,hl,hr,hf,ho,parent_path_cases (D := D) (P := P) s l hc' ho⟩

def Parent8 : Prop :=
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
          ∃ D : Display (q := q) F, ∃ P, ParentTest (exceptional (imageClosure V A) f) D P m

theorem parent_equiv8 : HP.Parent ↔ Parent8 := by
  constructor
  · rintro ⟨n,k,V,A,s,l,c,hc,hit,hno,h⟩
    refine ⟨n,k,V,A,s,l,c,hc,hit,hno,fun f pr => ?_⟩
    obtain ⟨_,_,K,field,alg,q,F,hq,hp,he,hn,i,hi,m,hm,hf,D,_⟩ := h f pr
    obtain ⟨hcl,hd,ht⟩ := at_parent8 s l hc pr hq hp he hm hf
    exact ⟨hcl,hd,K,field,alg,q,F,hq,hp,he,hn,i,hi,m,hm,hf,D,ht D⟩
  · rintro ⟨_,_,_,_,s,l,c,hc,_,hno,_⟩
    exact HP.parent_equiv.mp (parent_iff.mp (parent_failure s l c hc hno))

theorem resultI_failure_iff : ¬ Target ↔ Parent8 ∨ SurfaceFailure := by
  rw [EAC.ResultI.Count.HP.resultI_failure_iff,parent_equiv8]

end EAC.ResultI.Count.HP.Local
end
