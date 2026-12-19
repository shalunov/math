module
public import Curve9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo
open Local

variable {n k w : ℕ} {V : Set (Point n)} {A : Rows k n}
    {f : (Coord k → ℂ) → ℂ} {K : Type} [Field K] [Algebra ℂ K]
    {q : (Point k → ℂ) →ₐ[ℂ] K} {F : fiberRing q} {m : ℕ}
    {E : Set (Point k)} {D : Display (q := q) F} {P : Pattern (ExpIndex k)}

/-- The normalization has no extra geometric cost. At scale one the
degree-one features recover an ordinary bounded-coordinate atlas. -/
theorem charts_iff {p : ℕ} :
    Parametrizes n w p ↔ UnitCharts n p (order p w) := by
  refine ⟨?_,scale_charts⟩
  intro h A hA hd hb
  obtain ⟨K,hK⟩ := h A hA hd
  have hm : 1 < side p w := by
    have hp : 0 < mult p w ^ p := by unfold mult; positivity
    unfold side
    omega
  let a : Box p (side p w) := fun i => if i = 0 then ⟨1,hm⟩ else ⟨0,by omega⟩
  let lin : Fin n → Features n p (side p w) := fun j => (fun _ => j,a)
  have project (x : Space n) (j : Fin n) : powers 1 x (lin j) = x j := by
    change (∏ i, (x j / 1) ^ (a i).val) = x j
    rw [Finset.prod_eq_single 0]
    · simp [a]
    · intro i _ hi
      simp [a,hi]
    simp
  refine ⟨K,1,fun X hx => ?_⟩
  obtain ⟨g,hg,cover⟩ := hK X hx 1
  refine ⟨fun i t j => g i t (lin j),?_,?_⟩
  · intro i j
    obtain ⟨D,hD,he,bd⟩ := hg i
    refine ⟨?_,D (lin j),hD _,funext (he _),?_⟩
    · intro x hxc
      change |g i x (lin j)| ≤ 1
      rw [← he]
      exact bd _ 0 (fun _ => Nat.zero_le _) x hxc
    simpa using bd (lin j)
  intro x hX
  have hbox (i : Features n p (side p w)) : |powers 1 x i| ≤ 1 := by
    rw [powers,scaled,monomial,Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro j _
    rw [div_one,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb _ hx _ hX _)
  obtain ⟨i,t,ht,he⟩ := cover x hX hbox
  exact ⟨i,t,ht,funext fun j => (congrFun he (lin j)).trans (project x j)⟩

/-- No algebraic-cover alternative. The strict upper bound on p excludes
the ambient dimension. The unary special case also records failure of
the bounded-slope criterion. -/
def ChartGap (k w : ℕ) :=
  ∃ p, 0 < p ∧ p < k ∧ ¬UnitCharts k p (order p w) ∧ ¬Parametrizes k w p ∧
    (p = 1 → ¬CurveAtlas k (order 1 w))

theorem path9 (hn : 2 ≤ k) (hc : ClosedG E)
    (ho : Overflow (D.incidence E P) (12*m)) :
    (HasArc (D.incidence E P) ∧ WitnessArc D P E) ∨ ChartGap k (heightExponent k (12*m)) := by
  by_cases a : ChartGap k (heightExponent k (12*m))
  · exact .inr a
  refine Or.inl (arc_of_charts hn (m := m) ?_ hc D P ho)
  intro p hp hk
  by_contra hno
  apply a
  refine ⟨p,hp,hk,hno,fun hpw => hno (charts_iff.mp hpw),?_⟩
  rintro rfl h
  exact hno (curve_charts (by unfold order; omega) h)

def Case9 (E : Set (Point k)) (D : Display (q := q) F)
    (P : Pattern (ExpIndex k)) (m : ℕ) :=
  D.live E P ∧ LogRelation (D.incidence E P) ∧ ¬D.Few E P m ∧
    Overflow (D.incidence E P) (12*m) ∧
    ((HasArc (D.incidence E P) ∧ WitnessArc D P E) ∨ ChartGap k (heightExponent k (12*m)))

theorem at_parent9 (s : Surface V) (l : Minimal V A)
    (hc : AddDim (imageClosure V A) 1) (pr : Principal (imageClosure V A) (Liftable V A) f)
    (hq : Generic (imageClosure V A) q) (hp : Prime F)
    (he : ∀ H, fiberEval q H = 0 ↔ F ∣ H) (hm : 0 < m) {i : ExpIndex k}
    (h : ¬quarterBound (q := q) (exceptional (imageClosure V A) f) F i m) :
    ClosedG (exceptional (imageClosure V A) f) ∧
    ¬ AtLeast (exceptional (imageClosure V A) f) coords k ∧
    ∀ D : Display (q := q) F, ∃ P, Case9 (exceptional (imageClosure V A) f) D P m := by
  obtain ⟨hc',hd,hh⟩ := Local.at_parent8 s l hc pr hq hp he hm h
  refine ⟨hc',hd,fun D => ?_⟩
  obtain ⟨P,hl,hr,hf,ho,_⟩ := hh D
  exact ⟨P,hl,hr,hf,ho,path9 (D := D) (P := P) (parent_rank s l) hc' ho⟩

def Parent9 : Prop :=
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
          ∃ D : Display (q := q) F, ∃ P, Case9 (exceptional (imageClosure V A) f) D P m

theorem parent_equiv9 : Parent8 ↔ Parent9 := by
  constructor
  · rintro ⟨n,k,V,A,s,l,c,hc,hit,hno,h⟩
    refine ⟨n,k,V,A,s,l,c,hc,hit,hno,fun f pr => ?_⟩
    obtain ⟨_,_,K,field,alg,q,F,hq,hp,he,hn,i,hi,m,hm,hf,D,_⟩ := h f pr
    obtain ⟨hcl,hd,ht⟩ := at_parent9 s l hc pr hq hp he hm hf
    exact ⟨hcl,hd,K,field,alg,q,F,hq,hp,he,hn,i,hi,m,hm,hf,D,ht D⟩
  · rintro ⟨_,_,_,_,s,l,c,hc,_,hno,_⟩
    exact Local.parent_equiv8.mp (HP.parent_equiv.mp (parent_iff.mp (parent_failure s l c hc hno)))

theorem resultI_failure_iff : ¬ Target ↔ Parent9 ∨ SurfaceFailure := by
  rw [EAC.ResultI.Count.HP.Local.resultI_failure_iff,parent_equiv9]

end EAC.ResultI.Count.HP.Geo
end
