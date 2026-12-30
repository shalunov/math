import RR.Jump

/-!
§7, the partial diagonal at a prescribed generic. All effectiveness assertions
refer to the Chapter 8 evaluator on the monograph's actual oracle. The jump
decisions use density only. The fair-measure argument concerns the random
real, never the prescribed generic.
-/

open Set Encodable
open InvariantsUniversality.JPCube (exists_prefix)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape tapePrefix)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum

namespace FirstJump.Generic
noncomputable section
open scoped Classical
local notation "Rec" => ActualTotalRecursiveIn
variable {b y g r : Tape} {O : Set (ℕ →. ℕ)} {i k m : ℕ → ℕ}

/-- Meeting all dense opens enumerated with oracle x. Each program is partial
and only valid codes of finite binary words contribute to a level. -/
def MeetsDense (x g : Tape) : Prop :=
  ∀ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) f → ∀ n,
    Dense (oracleEnumeratedLevel f n) → g ∈ oracleEnumeratedLevel f n

private theorem checked_on_jump {P : ℕ → Prop} (h : Semi (tapeOracle b) P) :
    Check (tapeOracle (jumpTape b)) P := by
  obtain ⟨T,d,e⟩ := h
  exact (jump_ex (F := T) d).congr fun j => (e j).symm

private def Match (n : ℕ) (x z : Tape) : Prop :=
  ∀ j < n, tapeNat x j = tapeNat z j

private theorem match_iff (n : ℕ) (x z : Tape) :
    Match n x z ↔ x ∈ PiNat.cylinder z n := by
  rw [PiNat.mem_cylinder_iff]
  exact ⟨fun h j hj => RR.Prediction.same_bit (h j hj),
    fun h j hj => congrArg Bool.toNat (h j hj)⟩

private theorem join_read (hm : Rec (tapeOracle b) m) (hi : Rec (tapeOracle b) i) :
    Rec (tapeOracle b) (fun p => tapeNat (join (b,(m p).testBit)) (i p)) := by
  have hd : Rec (tapeOracle b) (fun n => n / 2) := .divideConst (by decide)
  have hv : Rec (tapeOracle b) (fun n => n % 2) := .modConst (by decide)
  have e : (fun p => tapeNat (join (b,(m p).testBit)) (i p)) =
      fun p => if i p % 2 = 0 then tapeNat b (i p / 2) else
        tapeNat (m p).testBit (i p / 2) := by
    funext p
    simp only [tapeNat,join,apply_ite Bool.toNat]
  rw [e]
  exact .branchZero (hv.comp hi) (lookup (hd.comp hi)) (digit_r hm (hd.comp hi))

/-- A checked computation on a finite guess for the joined tape. Its use is
bounded by the length of the proposed cylinder in the second coordinate. -/
private def Cert (b : Tape) (i k m : ℕ) : Prop :=
  ∃ t v a : ℕ, t ≤ k ∧ Valid a.testBit t ∧
    row t (tag (stack i.unpair.1)) i.unpair.2 v ∧
    Match t a.testBit (join (b,m.testBit))

private theorem cert_semi (hi : Rec (tapeOracle b) i)
    (hk : Rec (tapeOracle b) k) (hm : Rec (tapeOracle b) m) :
    Semi (tapeOracle b) (fun p => Cert b (i p) (k p) (m p)) := by
  unfold Cert
  apply semi_ex
  apply semi_ex
  apply semi_ex
  apply semi_check
  have d := hi.comp (projL (projL .left))
  apply Check.and (Check.le (projR (projL .left)) (hk.comp (projL (projL .left))))
  apply Check.and (valid_mask .right (projR (projL .left)))
  apply Check.and (check_row (projR (projL .left))
    ((RR.Compiler.prim RR.Compiler.stack_pr _).comp (projL d)) (projR d) (projR .left))
  unfold Match
  apply Check.all (projR (projL .left))
  exact Check.eq (digit_r (projR .left) .right)
    (join_read (hm.comp (projL (projL (projL .left)))) .right)

private theorem cert_sound {i k m : ℕ} (h : Cert b i k m) (hg : Match k g m.testBit) :
    jumpTape (join (b,g)) i = true := by
  obtain ⟨t,v,a,ht,va,ra,ma⟩ := h
  refine (jumpTape_spec _ _).mpr ⟨v,(records_exact _ _ _ _).mp
    ⟨t,valid_transfer va (fun j hj => ?_),ra⟩⟩
  rw [ma j hj]
  simp only [tapeNat,join,apply_ite Bool.toNat]
  by_cases h : j % 2 = 0
  · simp only [h,ite_true]
  simp only [h,ite_false]
  exact (hg (j/2) (by omega)).symm

private theorem cert_complete {i : ℕ} (h : jumpTape (join (b,g)) i = true) (k : ℕ) :
    ∃ n m : ℕ, k ≤ n ∧ Match n g m.testBit ∧ Cert b i n m := by
  obtain ⟨v,hv⟩ := (jumpTape_spec _ _).mp h
  obtain ⟨t,vt,rt⟩ := (records_exact _ _ _ _).mpr hv
  obtain ⟨m,_,hm⟩ := bit_cover g (max k t)
  obtain ⟨a,_,ha⟩ := bit_cover (join (b,g)) t
  refine ⟨max k t,m,le_max_left _ _,fun j hj => congrArg Bool.toNat (hm j hj).symm,
    t,v,a,le_max_right _ _,valid_transfer vt (fun j hj => congrArg Bool.toNat (ha j hj).symm),
    rt,fun j hj => ?_⟩
  simp only [tapeNat,ha j hj,join,hm (j/2) (by omega : j/2 < max k t)]

private def Uniform (b : Tape) (C : ℕ → ℕ → ℕ → Prop) :=
  ∀ {i k m : ℕ → ℕ}, Rec (tapeOracle b) i → Rec (tapeOracle b) k → Rec (tapeOracle b) m →
    Semi (tapeOracle b) (fun p => C (i p) (k p) (m p))

variable {C : ℕ → ℕ → ℕ → Prop}

private def Extends (C : ℕ → ℕ → ℕ → Prop) (i k m : ℕ) : Prop :=
  ∃ n q : ℕ, k ≤ n ∧ Match k q.testBit m.testBit ∧ C i n q

private theorem extends_semi (hc : Uniform b C) (hi : Rec (tapeOracle b) i)
    (hk : Rec (tapeOracle b) k) (hm : Rec (tapeOracle b) m) :
    Semi (tapeOracle b) (fun p => Extends C (i p) (k p) (m p)) := by
  unfold Extends
  apply semi_ex
  apply semi_ex
  apply Semi.and (semi_check (Check.le (hk.comp (projL .left)) (projR .left)))
  apply Semi.and _ (hc (hi.comp (projL .left)) (projR .left) .right)
  apply semi_check
  unfold Match
  apply Check.all (hk.comp (projL .left))
  exact Check.eq (digit_r (projR .left) .right)
    (digit_r (hm.comp (projL (projL .left))) .right)

private def Verdict (C : ℕ → ℕ → ℕ → Prop) (i k m : ℕ) : Prop :=
  C i k m ∨ ¬ Extends C i k m

private def deciding (C : ℕ → ℕ → ℕ → Prop) (i : ℕ) : Set Tape :=
  {g | ∃ k m : ℕ, Verdict C i k m ∧ Match k g m.testBit}

private theorem deciding_dense (C : ℕ → ℕ → ℕ → Prop) (i : ℕ) : Dense (deciding C i) := by
  apply dense_iff_inter_open.mpr
  rintro U hu ⟨x,hx⟩
  obtain ⟨k,_,hU⟩ := exists_prefix hu hx 0
  obtain ⟨m,_,hm⟩ := bit_cover x k
  by_cases h : Extends C i k m
  · obtain ⟨n,q,_,hq,c⟩ := h
    refine ⟨q.testBit,hU ?_,n,q,Or.inl c,fun _ _ => rfl⟩
    exact PiNat.mem_cylinder_iff.mpr fun j hj =>
      (RR.Prediction.same_bit (hq j hj)).trans (hm j hj)
  exact ⟨x,hx,k,m,Or.inr h,fun j hj => congrArg Bool.toNat (hm j hj).symm⟩

private theorem deciding_hit (hc : Uniform b C) (le : ActualTuringLe b y) (gen : MeetsDense (jumpTape y) g)
    (i : ℕ) : g ∈ deciding C i := by
  have c := checked_on_jump (hc (.const i) (projL .right) (projR .right))
  have u := checked_on_jump (extends_semi hc (.const i) (projL .right) (projR .right))
  obtain ⟨f,hf,e⟩ := RR.Prediction.guard (semi_check (c.or u.not))
    (prefix_r (projR .right) (projL .right))
  have he : oracleEnumeratedLevel f 0 = deciding C i := by
    ext z
    simp only [oracleEnumeratedLevel,Set.mem_ofPred_eq,e,Nat.unpair_pair,
      encode_injective.eq_iff]
    constructor
    · rintro ⟨p,w,⟨h,hw⟩,hz⟩
      rw [hw, rawCylinder_at] at hz
      exact ⟨p.unpair.1,p.unpair.2,h,(match_iff _ _ _).mpr hz⟩
    rintro ⟨k,m,h,hz⟩
    refine ⟨Nat.pair k m,tapePrefix m.testBit k,by simpa [Verdict] using h,?_⟩
    rw [rawCylinder_at]
    exact (match_iff _ _ _).mp hz
  rw [← he]
  exact gen f (recursive_oracle_mono (jumpTape_mono le) hf) 0 (he ▸ deciding_dense C i)

private theorem extension_of_halt {i k m : ℕ} (hg : Match k g m.testBit)
    (h : jumpTape (join (b,g)) i = true) : Extends (Cert b) i k m := by
  obtain ⟨n,q,hn,hq,c⟩ := cert_complete h k
  exact ⟨n,q,hn,fun j hj => (hq j (hj.trans_le hn)).symm.trans (hg j hj),c⟩

/-- A prescribed tape meeting the dense opens relative to the stronger jump
meets or avoids every c.e. open of the base. Avoidance has a finite witness. -/
theorem one_generic (le : ActualTuringLe b y) (gen : MeetsDense (jumpTape y) g)
    (f : ℕ →. ℕ) (hf : Nat.RecursiveIn (tapeOracle b) f) (l : ℕ) :
    g ∈ oracleEnumeratedLevel f l ∨
      ∃ k, Disjoint (PiNat.cylinder g k) (oracleEnumeratedLevel f l) := by
  obtain ⟨c,rfl⟩ := recursiveIn_denoted (tapeNat b) hf
  rw [← stages_exact]
  let U (i k m : ℕ) := seen b (tag c) i k m.testBit
  have hu : Uniform b U := fun {_ _ _} hi hk hm =>
    semi_check (seen_r (.const _) hi hk hm)
  obtain ⟨k,m,v,gm⟩ := deciding_hit hu le gen l
  rcases v with p | a
  · exact Or.inl (mem_iUnion.mpr ⟨k,stage_mem.mpr
      (seen_reads le_rfl _ _ (fun j hj => (RR.Prediction.same_bit (gm j hj)).symm) p)⟩)
  refine Or.inr ⟨k,disjoint_left.mpr ?_⟩
  intro x hx hx'
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
  obtain ⟨q,_,hq⟩ := bit_cover x (max k n)
  refine a ⟨max k n,q,le_max_left _ _,fun j hj => ?_,?_⟩
  · exact (congrArg Bool.toNat ((hq j (hj.trans_le (le_max_left _ _))).trans
      (PiNat.mem_cylinder_iff.mp hx j hj))).trans (gm j hj)
  exact seen_reads le_rfl x q.testBit (fun j hj => (hq j hj).symm)
    (seen_mono (le_max_right _ _) (stage_mem.mp hn))

/-- The generic is prescribed. A certificate or a prefix with no convergent
extension gives a terminating decision using only the base jump and the generic. -/
theorem jump_join (le : ActualTuringLe b y) (gen : MeetsDense (jumpTape y) g) :
    ActualTuringLe (jumpTape (join (b,g))) (join (jumpTape b,g)) := by
  let z := join (jumpTape b,g)
  let D (i p : ℕ) := Verdict (Cert b) i p.unpair.1 p.unpair.2 ∧
    Match p.unpair.1 g p.unpair.2.testBit
  have ex (i : ℕ) : ∃ p, D i p := by
    obtain ⟨k,m,h,hg⟩ := deciding_hit (C := Cert b) (fun {_ _ _} => cert_semi) le gen i
    exact ⟨Nat.pair k m,by simpa only [D,Nat.unpair_pair] using And.intro h hg⟩
  have c : Check (tapeOracle z) (fun p : ℕ =>
      Cert b p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2) :=
    recursive_oracle_mono (join_projects (jumpTape b) g).1
      (checked_on_jump (cert_semi .left (projL .right) (projR .right)))
  have u : Check (tapeOracle z) (fun p : ℕ =>
      Extends (Cert b) p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2) :=
    recursive_oracle_mono (join_projects (jumpTape b) g).1
      (checked_on_jump (extends_semi (C := Cert b) (fun {_ _ _} => cert_semi) .left (projL .right) (projR .right)))
  have h : Check (tapeOracle z) (fun p => D p.unpair.1 p.unpair.2) := by
    apply Check.and (c.or u.not)
    unfold Match
    apply Check.all (projL .right)
    exact Check.eq (ActualTotalRecursiveIn.comp (join_projects (jumpTape b) g).2 .right)
      (digit_r (projR (projR .left)) .right)
  obtain ⟨f,hf,fd⟩ := Semi.choose (P := D) (semi_check h) ex
  have d := c.reindex (.pair .id hf)
  simp only [Nat.unpair_pair] at d
  have e : (fun i => flag (Cert b i (f i).unpair.1 (f i).unpair.2)) =
      tapeNat (jumpTape (join (b,g))) := by
    funext i
    have a : D i (f i) := fd i
    have t : Cert b i (f i).unpair.1 (f i).unpair.2 ↔ jumpTape (join (b,g)) i = true :=
      ⟨fun v => cert_sound v a.2,fun j => a.1.resolve_right
        (fun n => n (extension_of_halt a.2 j))⟩
    rw [t]
    unfold tapeNat
    cases jumpTape (join (b,g)) i <;> simp [flag]
  unfold Check at d
  rw [e] at d
  exact d

/-- Equality to a binary prefix includes convergence of every one of its
entries. There is no totality assumption about the rest of the row. -/
def RowMatches (b r : Tape) (e : ℕ) : Prop :=
  ∀ i < e, Evaluates (tapeNat b) (exprAt e) i (tapeNat r i)

private theorem expression_tag (h : Rec O i) :
    Rec O (fun p => tag (exprAt (i p))) := by
  have q := (RR.Compiler.prim RR.Compiler.stack_pr O).comp
    ((h.pair (.const 0)).sum (.const 1))
  simpa only [Function.comp_def,stack_single] using q

private theorem rows_semi (b : Tape) :
    Semi (tapeOracle b) (fun p => RowMatches b p.unpair.2.testBit (p.unpair.1 + 2)) := by
  simp only [RowMatches,← records_exact,records]
  apply semi_all (.sum .left (.const 2))
  apply semi_ex
  exact semi_check ((check_valid .right).and
    (check_row .right (expression_tag (.sum (projL (projL .left)) (.const 2)))
      (projR .left) (digit_r (projR (projL .left)) (projR .left))))

/-- The Chapter 8 tail test uses words of length k+2. Taking e = k+2
leaves only two additional indices in the finite initial segment. -/
theorem finite_rows (ml : MartinLofRelative b r) :
    {e | RowMatches b r e}.Finite := by
  let P (k m : ℕ) := RowMatches b m.testBit (k+2)
  have unique (k a c : ℕ) (ha : P k a) (hc : P k c) :
      RR.Prediction.word k a = RR.Prediction.word k c :=
    prefix_eq fun i hi => RR.Prediction.same_bit (evaluates_unique (ha i hi) (hc i hi))
  obtain ⟨l,hl⟩ := RR.Prediction.prediction (P := P) (rows_semi b) unique ml
  apply (Set.finite_lt_nat (l+2)).subset
  intro e he
  change e < l+2
  by_contra! h
  let k := e - 2
  have hk : k + 2 = e := by omega
  obtain ⟨m,_,hm⟩ := bit_cover r (k+2)
  apply hl k (by omega)
  refine ⟨m,?_,?_⟩
  · intro j hj
    have hrow : RowMatches b r (k+2) := hk.symm ▸ (show RowMatches b r e from he)
    simpa only [tapeNat,hm j hj] using hrow j hj
  rw [RR.Prediction.word,rawCylinder_at]
  exact PiNat.mem_cylinder_iff.mpr fun j hj => (hm j hj).symm

/-- A partial-diagonal coincidence for an approximation indexed by stages. -/
def Coincides (b : Tape) (a : ℕ → Tape) (e : ℕ) : Prop :=
  ∃ s ≥ e, RowMatches b (a s) e

theorem finite_coincidences (ml : MartinLofRelative (join (b,g)) r) :
    {e | Coincides b (fun _ => r) e}.Finite := by
  have h : MartinLofRelative b r := fun f hf =>
    ml f (recursive_oracle_mono (join_projects b g).1 hf)
  exact (finite_rows h).subset fun _ ⟨_,_,u⟩ => u

/-- Uniform bit computation on a pair of stage and position indices. -/
def ComputableApproximation (x r : Tape) (a : ℕ → Tape) : Prop :=
  Rec (tapeOracle x) (fun p => tapeNat (a p.unpair.1) p.unpair.2) ∧
    ∀ j, ∃ N, ∀ s ≥ N, a s j = r j

/-- Consequence of the jump equality from the first-jump interval corollary.
The same cone base works at b and at b joined with the prescribed generic.
The statement is uniform over all representatives and all eligible randoms. -/
theorem prescribed {H : ActualDegrees → ActualDegrees}
    (hj : RR.Cone (fun b => H (actualDegree b) = actualDegree (jumpTape b))) :
    RR.Cone (fun b => ∀ y, H (actualDegree b) = actualDegree y →
      ∀ g, MeetsDense (jumpTape y) g →
        ActualTuringLe (jumpTape (join (b,g))) (join (jumpTape b,g)) ∧
        ActualTuringLe (join (jumpTape b,g)) (join (y,g)) ∧
        ∀ v, H (actualDegree (join (b,g))) = actualDegree v →
        ∀ r, MartinLofRelative (join (b,g)) r → ActualTuringLe r v →
          ComputableApproximation (join (y,g)) r (fun _ => r) ∧
          {e | Coincides b (fun _ => r) e}.Finite) := by
  obtain ⟨c,hc⟩ := hj
  refine ⟨c,fun b hb y hy g hg => ?_⟩
  have hy' := ((actualDegree_eq_iff _ _).mp ((hc b hb).symm.trans hy)).1
  have h₁ := jump_join (ActualTuringLe.trans (le_jumpTape b) hy') hg
  have h₂ : ActualTuringLe (join (jumpTape b,g)) (join (y,g)) :=
    join_mono hy' (ActualTuringLe.refl _)
  refine ⟨h₁,h₂,fun v hv r ml hr => ?_⟩
  have hj' := hc (join (b,g)) (hb.trans (join_projects b g).1)
  have hv' := ((actualDegree_eq_iff _ _).mp (hv.symm.trans hj')).1
  have rr := hr.trans (hv'.trans (h₁.trans h₂))
  exact ⟨⟨ActualTotalRecursiveIn.comp rr .right,fun _ => ⟨0,fun _ _ => rfl⟩⟩,
    finite_coincidences ml⟩

end
end FirstJump.Generic
