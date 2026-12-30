import FirstJump.Transfer.Effective

namespace FirstJump.Transfer
open Set MeasureTheory Filter
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR.Enum
open scoped ENNReal Topology Classical
noncomputable section
local notation "R" => ActualTotalRecursiveIn
variable {y z : Tape} {x a b : ℕ → ℝ} {α β : ℝ} {k : ℕ}
  {O : Set (ℕ →. ℕ)} {n : ℕ → ℕ} {L : ℕ → ℝ}

theorem bad_effective (ra : RC (tapeOracle y) a) (rb : RC (tapeOracle y) b)
    (ha : Approx a α) : Intervals y (fun n => bad a b (2^(n+1))) := by
  have rk : R (tapeOracle y) (fun p : ℕ => p.unpair.1 + 1) := .sum .left (.const 1)
  have r := ra.nodes rb ha rk .right
  have t := ra.nodes rb ha rk (.sum .right (.const 1))
  refine ⟨fun _ => True,_,_,_,semi_check ((Check.eq .zero .zero).congr (by simp)),
    r.max (rb.reindex .right),RC.zero,t,fun n u => ?_⟩
  simp only [bad,left,mem_iUnion,Nat.unpair_pair,sub_zero,true_and]

theorem comparison (ra : RC (tapeOracle y) a) (rb : RC (tapeOracle y) b)
    (ha : Approx a α) (hb : Approx b (scalar z)) (hz : MartinLofRelative y z) :
    ∃ (k : ℕ) (x : ℕ → ℝ), RC (tapeOracle y) x ∧ Grid x a (scalar z) (2^k) := by
  have mass (n : ℕ) : fairHaar (scalar ⁻¹' bad a b (2^(n+1))) ≤ fairTestBudget n := by
    have mo : IsOpen (bad a b (2^(n+1))) := isOpen_iUnion fun _ => isOpen_Ioo
    refine (binary.source_le mo.measurableSet).trans ((bad_cost ha b (by positivity)).trans_eq ?_)
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow
      (by norm_num),ENNReal.ofReal_ofNat,ENNReal.inv_pow]
    rfl
  obtain ⟨n,h⟩ := (bad_effective ra rb ha).pull.miss hz mass
  have r := ra.nodes rb ha (.const (n+1)) .id
  exact ⟨n+1,_,r,missed ha hb (by positivity) (r.irr (irrational hz)) h⟩

/-- Total rational arithmetic on candidate segments.  Outside the guard
the value is irrelevant, and no denominator test on the limit is needed. -/
def answer (x a : ℕ → ℝ) (s : ℕ) (q : ℝ) : ℝ :=
  a s + max (a (s+1) - a s) 0 / max (x (s+1) - x s) 0 * max (q - x s) 0

theorem answer_exact (ha : Approx a α) (g : Grid x a β (2^k))
    {s : ℕ} {q : ℝ} (hl : x s ≤ q) (hu : q < x (s+1)) :
    answer x a s q = interp x a q := by
  rw [interp_eq g hl hu,answer,chord,max_eq_left (sub_nonneg.mpr (ha.inc s.le_succ)),
    max_eq_left (sub_nonneg.mpr (g.inc s.le_succ)),max_eq_left (sub_nonneg.mpr hl)]

theorem answer_recursive (ra : RC O a) (rx : RC O x) (rn : R O n) (rl : RC O L) :
    RC O (fun i => answer x a (n i) (L i)) := by
  have rs := rn.sum (.const 1)
  exact (ra.reindex rn).add ((((ra.reindex rs).cut (ra.reindex rn)).div
    ((rx.reindex rs).cut (rx.reindex rn))).mul (rl.cut (rx.reindex rn)))

/-- A partial rational evaluation program represented by its c.e. graph.
The input and output both use the actual natural-number rational code. -/
theorem interp_graph (ra : RC O a) (rx : RC O x) (ha : Approx a α)
    (g : Grid x a β (2^k)) :
    Semi O (fun p : ℕ => rat p.unpair.1 < β ∧
      rat p.unpair.2 = interp x a (rat p.unpair.1)) := by
  let F (p s : ℕ) := x s ≤ rat p.unpair.1 ∧ rat p.unpair.1 < x (s+1) ∧
    rat p.unpair.2 = answer x a s (rat p.unpair.1)
  have q := RC.code (projL (ActualTotalRecursiveIn.left (O:=O)))
  have t := RC.code (projR (ActualTotalRecursiveIn.left (O:=O)))
  have w := answer_recursive ra rx .right q
  have ck : Check O (fun r : ℕ => F r.unpair.1 r.unpair.2) :=
    ((rx.reindex .right).le q).and ((q.compare (rx.reindex (.sum .right (.const 1)))).and
      (((t.le w).and (w.le t)).congr fun _ => le_antisymm_iff.symm))
  apply (semi_ex (F:=F) (semi_check ck)).congr
  intro p
  constructor
  · rintro ⟨s,l,u,e⟩
    exact ⟨u.trans (g.below _),e.trans (answer_exact ha g l u)⟩
  · rintro ⟨b,e⟩
    obtain ⟨s,l,u⟩ := segment g ⟨rat_nonneg _,b⟩
    exact ⟨s,l,u,e.trans (answer_exact ha g l u).symm⟩


/-- Search for an actual segment and return a single rational code.  Even on
input outside the domain, neither oracle is asked for a cut of the limit. -/
theorem interp_program (ra : RC O a) (rx : RC O x) (ha : Approx a α)
    (g : Grid x a β (2^k)) :
    ∃ p : ℕ →. ℕ, Nat.RecursiveIn O p ∧
      (∀ i, (p i).Dom ↔ rat i < β) ∧
      ∀ i v, v ∈ p i → rat v = interp x a (rat i) ∧ rat v < α := by
  let ok (i n : ℕ) := x n ≤ rat i ∧ rat i < x (n+1)
  have ck : Check O (fun p : ℕ => ok p.unpair.1 p.unpair.2) :=
    ((rx.reindex .right).le (RC.code .left)).and
      ((RC.code .left).compare (rx.reindex (.sum .right (.const 1))))
  let f (p : ℕ) := Part.some (flag (¬ ok p.unpair.1 p.unpair.2))
  let test (i n : ℕ) := (fun m : ℕ => decide (m = 0)) <$> f (Nat.pair i n)
  let search (i : ℕ) := Nat.rfind (test i)
  have rs : Nat.RecursiveIn O search := .rfind ck.not
  have sd (i : ℕ) : (search i).Dom ↔ rat i < β := by
    have e : (search i).Dom ↔ ∃ n, ok i n := by
      refine Iff.trans (Nat.rfind_dom (p:=test i)) ?_
      simp [test,f,flag,Functor.map]
    exact e.trans ⟨fun ⟨n,_,u⟩ => u.trans (g.below _),
      fun h => segment g ⟨rat_nonneg i,h⟩⟩
  have spec (i n : ℕ) (hn : n ∈ search i) : ok i n := by
    simpa [test,f,flag,Functor.map] using (Nat.rfind_spec (p:=test i) hn)
  obtain ⟨w,hw,ew⟩ := (answer_recursive ra rx .right (RC.code .left)).name
  let p (i : ℕ) := (Nat.pair <$> Part.some i <*> search i).bind fun t => Part.some (w t)
  have rp : Nat.RecursiveIn O p :=
    .comp hw (.pair (ActualTotalRecursiveIn.id) rs)
  have mem (i v : ℕ) : v ∈ p i ↔ ∃ n, n ∈ search i ∧ v = w (Nat.pair i n) := by
    simp [p,Part.mem_bind_iff,Functor.map,Seq.seq]
  refine ⟨p,rp,fun i => ?_,fun i v hv => ?_⟩
  · rw [← sd,Part.dom_iff_mem,Part.dom_iff_mem]
    simp only [mem]
    exact ⟨fun ⟨_,n,h,_⟩ => ⟨n,h⟩,fun ⟨n,h⟩ => ⟨_,n,h,rfl⟩⟩
  · obtain ⟨n,h,rfl⟩ := (mem i v).mp hv
    obtain ⟨l,u⟩ := spec i n h
    have eq : rat (w (Nat.pair i n)) = interp x a (rat i) := by
      rw [← ew,Nat.unpair_pair,answer_exact ha g l u]
    exact ⟨eq,eq.trans_lt (endpoint ha g ⟨rat_nonneg i,u.trans (g.below _)⟩).1⟩

/-- Identify the transported set exactly with the construction on dyadic
interiors, including strict comparisons on every rational window. -/
theorem move_dyadic {E : Set Tape} (he : IsOpen E) (x a : ℕ → ℝ) (β c : ℝ) :
    move fairHaar scalar E x a β c =
      move volume id (dyadic RR.Binary.num E) x a β c := by
  ext t
  simp only [move,qualifies,Set.mem_ofPred_eq,Set.preimage_id,
    binary.dyadic_inter he measurableSet_Ioo]

/-- One uniform positive program per input enumeration. The only level
advice is the integer k selected by the missed test. -/
theorem move_effective {U : ℕ → Set Tape} (hU : Levels y U)
    (ra : RC (tapeOracle y) a) (rx : RC (tapeOracle y) x)
    (ha : Approx a α) (g : Grid x a β (2^k)) :
    Intervals y (fun n => move fairHaar scalar (U (n+k+3)) x a β (2^k)) := by
  let I (p : ℕ) := p.unpair.2.unpair.1
  let J (p : ℕ) := p.unpair.2.unpair.2.unpair.1
  let S (p : ℕ) := p.unpair.2.unpair.2.unpair.2
  have i : RC (tapeOracle y) (fun p => rat (I p)) := RC.code (projL .right)
  have j : RC (tapeOracle y) (fun p => rat (J p)) := RC.code (projL (projR .right))
  have s : R (tapeOracle y) S := projR (projR .right)
  have l : R (tapeOracle y) (fun p : ℕ => p.unpair.1 + k + 3) :=
    .sum (.sum .left (.const k)) (.const 3)
  have guard := (strict_semi hU l i j).and (semi_check
    ((j.le RC.one).and (((rx.reindex s).le i).and
      (i.compare (rx.reindex (s.sum (.const 1)))))))
  have ans := answer_recursive ra rx s i
  refine ⟨_,_,_,_,guard,ans,RC.zero,ans.add
    ((RC.pow2 (.const k)).mul (j.cut i)),fun n t => ?_⟩
  simp only [I,J,S,Nat.unpair_pair,sub_zero]
  constructor
  · rintro ⟨i,j,⟨lt,le,lb,pr⟩,h⟩
    obtain ⟨s,u,w⟩ := segment g ⟨rat_nonneg _,lb⟩
    refine ⟨Nat.pair i (Nat.pair j s),?_⟩
    simp only [Nat.unpair_pair]
    rw [answer_exact ha g u w,max_eq_left (sub_nonneg.mpr lt.le)]
    exact ⟨⟨⟨lt,pr⟩,le,u,w⟩,h⟩
  · rintro ⟨p,⟨⟨lt,pr⟩,le,u,w⟩,h⟩
    rw [answer_exact ha g u w,max_eq_left (sub_nonneg.mpr lt.le)] at h
    exact ⟨_,_,⟨lt,le,w.trans (g.below _),pr⟩,h⟩

end
end FirstJump.Transfer
