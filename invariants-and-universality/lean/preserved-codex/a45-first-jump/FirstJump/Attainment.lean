import FirstJump.Conditioned
import Mathlib.Order.PiLex
import RR.Universal
import RR.Cells
import RR.Approximation
import IUYuMassQueries

/-!
# Attaining a lexicographic minimum on a positive set of outer tapes

All topological codes below are chosen before the base tape.  The critical
null-class argument uses the oracle of the pair consisting of the base and
the selected minimum.  Only after this argument is it legitimate to intersect
with the conull event supplied by the adjoining lemma.
-/

open Set MeasureTheory Filter Encodable
open scoped Classical ENNReal Topology
open InvariantsUniversality.JPCube (fairHaar exists_prefix)
open InvariantsUniversality.Chapter8.RawBudgetGame
  (Tape Word tapePrefix rawCylinder rawCylinder_closed)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.MissingMass
  (join join_continuous split split_join split_continuous)
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum

namespace FirstJump.Attainment
noncomputable section

/-- Lexicographic order, with the bit at position zero compared first. -/
def Least (S : Set Tape) (z : Tape) : Prop := z ∈ S ∧ ∀ w ∈ S, toLex z ≤ toLex w

theorem Least.unique {S : Set Tape} {z w : Tape} (a : Least S z) (b : Least S w) : z = w :=
  toLex.injective (le_antisymm (a.2 w b.1) (b.2 z a.1))

theorem closed_initial (w : Tape) : IsClosed {z : Tape | toLex z ≤ toLex w} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨n,h,e⟩ := (show toLex w < toLex x from lt_of_not_ge hx)
  refine ⟨PiNat.cylinder x (n+1),?_,PiNat.isOpen_cylinder _ _ _,PiNat.self_mem_cylinder _ _⟩
  intro y hy
  have a := PiNat.mem_cylinder_iff.mp hy
  change ¬ toLex y ≤ toLex w
  apply not_le.mpr
  refine ⟨n,fun j hj => (h j hj).trans (a j (Nat.lt_succ_of_lt hj)).symm,?_⟩
  change w n < y n
  rw [a n (Nat.lt_succ_self n)]
  exact e

theorem least_exists {S : Set Tape} (c : IsClosed S) (s : S.Nonempty) : ∃ z, Least S z := by
  let : Nonempty S := s.to_subtype
  let D (w : S) := S ∩ {z : Tape | toLex z ≤ toLex w.val}
  have cl (w : S) : IsClosed (D w) := c.inter (closed_initial _)
  have d : Directed (· ⊇ ·) D := by
    intro x y
    rcases le_total (toLex x.val) (toLex y.val) with h|h
    · exact ⟨x,Subset.rfl,fun _ p => ⟨p.1,le_trans p.2 h⟩⟩
    exact ⟨y,fun _ p => ⟨p.1,le_trans p.2 h⟩,Subset.rfl⟩
  obtain ⟨z,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D d
    (fun w => ⟨w.val,w.property,le_refl (toLex w.val)⟩) (fun w => (cl w).isCompact) cl
  exact ⟨z,(mem_iInter.mp h (Classical.arbitrary S)).1,fun w hw => (mem_iInter.mp h ⟨w,hw⟩).2⟩

/-- Effective closedness uses the actual partial oracle enumerator on words. -/
def ClosedOver (x : Tape) (S : Set Tape) : Prop :=
  ∃ g : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) g ∧ oracleEnumeratedLevel g 0 = Sᶜ

variable {x z : Tape} {S : Set Tape}

/-- The same one-program representation as the A.4.3 bank, specialized
to a single level for the open complement. -/
theorem closed_iff_index :
    ClosedOver x S ↔ ∃ e, Prod.mk x ⁻¹' actualTestLevel e 0 = Sᶜ := by
  constructor
  · rintro ⟨g,h,t⟩
    obtain ⟨c,rfl⟩ := recursiveIn_denoted (tapeNat x) h
    exact ⟨exprIndex c,by rwa [actualTestLevel_section_exact,exprAt_index]⟩
  rintro ⟨e,t⟩
  rw [actualTestLevel_section_exact] at t
  exact ⟨_,denote_recursiveIn _ _,t⟩

theorem ClosedOver.closed (d : ClosedOver x S) : IsClosed S := by
  obtain ⟨g,_,e⟩ := d
  exact isOpen_compl_iff.mp (e ▸ oracleEnumeratedLevel_open g 0)

/-- Enumerate a union of finite-read sets, uniformly in the level.
The stage and the candidate binary prefix are numerical inputs. -/
theorem emit (B : ℕ → ℕ → Tape → Prop) (rd : ∀ k n, Reads n (B k n))
    (hc : Check (tapeOracle x) (fun p =>
      B p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2.testBit)) :
    ∃ g : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) g ∧
      ∀ k, oracleEnumeratedLevel g k = ⋃ n, {y | B k n y} := by
  obtain ⟨g,hg,e⟩ := RR.Prediction.guard (semi_check hc)
    (prefix_r (projR .right) (projL .right))
  refine ⟨g,hg,fun k => ?_⟩
  ext y
  simp only [oracleEnumeratedLevel,mem_ofPred_eq,e,Nat.unpair_pair,encode_injective.eq_iff,
    mem_iUnion]
  constructor
  · rintro ⟨i,w,⟨u,rfl⟩,v⟩
    rw [rawCylinder_at] at v
    exact ⟨i.unpair.1,rd _ _ _ _ (fun j hj => (PiNat.mem_cylinder_iff.mp v j hj).symm) u⟩
  rintro ⟨n,hn⟩
  obtain ⟨a,_,ha⟩ := bit_cover y n
  refine ⟨Nat.pair n a,tapePrefix a.testBit n,?_,?_⟩
  · simp only [Nat.unpair_pair,and_true]
    exact rd _ _ _ _ (fun j hj => (ha j hj).symm) hn
  rw [rawCylinder_at]
  exact PiNat.mem_cylinder_iff.mpr fun j hj => (ha j hj).symm

theorem closed_of_checks (B : ℕ → Tape → Prop) (rd : ∀ n, Reads n (B n))
    (hc : Check (tapeOracle x) (fun p => B p.unpair.1 p.unpair.2.testBit))
    (he : ∀ y, y ∈ S ↔ ∀ n, B n y) : ClosedOver x S := by
  obtain ⟨g,hg,e⟩ := emit (fun _ n y => ¬ B n y)
    (fun _ n u v h p q => p (rd n v u (fun j hj => (h j hj).symm) q))
    (hc.not.reindex .right)
  refine ⟨g,hg,?_⟩
  ext y
  simp only [e,mem_iUnion,mem_ofPred_eq,mem_compl_iff,he,not_forall]

/-- The prefix incidence table of a fixed closed relation.  Its third
coordinate ranges over every description of the same finite word. -/
def code (D : Set (Tape × Tape)) : Tape := fun p =>
  decide (∃ r ∈ D, r.1 ∈ PiNat.cylinder p.unpair.2.unpair.1.testBit p.unpair.1 ∧
    r.2 ∈ PiNat.cylinder p.unpair.2.unpair.2.testBit p.unpair.1)

def near (D : Set (Tape × Tape)) (x : Tape) (n : ℕ) (y : Tape) :=
  ∃ r ∈ D, r.1 ∈ PiNat.cylinder x n ∧ r.2 ∈ PiNat.cylinder y n

theorem cyl_eq {u v : Tape} {n : ℕ} (h : ∀ i < n, u i = v i) :
    PiNat.cylinder u n = PiNat.cylinder v n := by
  exact PiNat.mem_cylinder_iff_eq.mp (PiNat.mem_cylinder_iff.mpr h)

theorem near_all {D : Set (Tape × Tape)} (cl : IsClosed D) (x y : Tape) :
    (x,y) ∈ D ↔ ∀ n, near D x n y := by
  constructor
  · exact fun u n => ⟨(x,y),u,PiNat.mem_cylinder_iff.mpr fun _ _ => rfl,
      PiNat.mem_cylinder_iff.mpr fun _ _ => rfl⟩
  intro h
  by_contra hx
  obtain ⟨U,V,opU,opV,xU,yV,sub⟩ :=
    isOpen_prod_iff.mp cl.isOpen_compl x y hx
  obtain ⟨n,_,hu⟩ := exists_prefix opU xU 0
  obtain ⟨m,le,hv⟩ := exists_prefix opV yV n
  obtain ⟨p,hp,a,b⟩ := h m
  exact sub (show p ∈ U ×ˢ V from ⟨hu (PiNat.mem_cylinder_iff.mpr fun i hi =>
    PiNat.mem_cylinder_iff.mp a i (hi.trans_le le)),hv b⟩) hp

theorem near_check {D : Set (Tape × Tape)} (u : ActualTuringLe (code D) x) :
    Check (tapeOracle x) (fun p => near D x p.unpair.1 p.unpair.2.testBit) := by
  let Q (p a : ℕ) :=
    (∀ i < p.unpair.1, tapeNat a.testBit i = tapeNat x i) ∧
    tapeNat (code D) (Nat.pair p.unpair.1 (Nat.pair a p.unpair.2)) = 1
  have d : Check (tapeOracle x) (fun k => Q k.unpair.1 k.unpair.2) :=
    (Check.all (F:=fun k i => tapeNat k.unpair.2.testBit i = tapeNat x i)
      (projL .left) (Check.eq (digit_r (projR .left) .right) (lookup .right))).and
      (Check.eq (ActualTotalRecursiveIn.comp u (.pair (projL .left) (.pair .right (projR .left))))
        (.const 1))
  apply (Check.ex (F:=Q) (twoPow .left) d).congr
  intro p
  have key (a : ℕ) (h : ∀ i < p.unpair.1, a.testBit i = x i) :
      tapeNat (code D) (Nat.pair p.unpair.1 (Nat.pair a p.unpair.2)) = 1 ↔
        near D x p.unpair.1 p.unpair.2.testBit := by
    simp only [tapeNat,code,near,Nat.unpair_pair,cyl_eq h,Bool.toNat_eq_one,decide_eq_true_eq]
  constructor
  · rintro ⟨a,_,h,v⟩
    exact (key a (fun i hi => RR.Prediction.same_bit (h i hi))).mp v
  intro t
  obtain ⟨a,ha,e⟩ := bit_cover x p.unpair.1
  exact ⟨a,ha,fun i hi => congrArg Bool.toNat (e i hi),(key a e).mpr t⟩

theorem closed_section {D : Set (Tape × Tape)} (cl : IsClosed D)
    (u : ActualTuringLe (code D) x) : ClosedOver x (Prod.mk x ⁻¹' D) :=
  closed_of_checks (near D x)
    (fun _ _ _ e p => by unfold near at *; rwa [← cyl_eq e]) (near_check u) (near_all cl x)

/-- If a closed class has measure zero, its computable clopen supersets
eventually have arbitrarily small mass.  Find a suitable stage for each
level using the exact integer count of its surviving cells. -/
theorem positive_of_random (hc : ClosedOver x S) (hz : z ∈ S)
    (r : MartinLofRelative x z) : 0 < fairHaar S := by
  by_contra! h
  obtain ⟨g,hg,he⟩ := hc
  obtain ⟨c,rfl⟩ := recursiveIn_denoted (tapeNat x) hg
  rw [← stages_exact] at he
  let D (n : ℕ) := (stage x (tag c) 0 n).carrierᶜ
  have eq : (⋂ n, D n) = S := by
    unfold D
    rw [← compl_iUnion,he,compl_compl]
  have a : Antitone D := fun _ _ l => compl_subset_compl.mpr (stage_mono _ _ _ l)
  have m (n : ℕ) : MeasurableSet (D n) :=
    (stage x (tag c) 0 n).carrier_clopen.1.measurableSet.compl
  have t := tendsto_measure_iInter_atTop (μ:=fairHaar) (s:=D)
    (fun n => (m n).nullMeasurableSet) a ⟨0,measure_ne_top _ _⟩
  rw [eq,nonpos_iff_eq_zero.mp h] at t
  have rd (n : ℕ) : Reads n (D n) := by
    intro u v e p q
    exact p (stage_mem.mpr (seen_reads le_rfl v u (fun j hj => (e j hj).symm) (stage_mem.mp q)))
  have test {f l : ℕ → ℕ} (hf : ActualTotalRecursiveIn (tapeOracle x) f)
      (hl : ActualTotalRecursiveIn (tapeOracle x) l) :
      Check (tapeOracle x) (fun i => (l i).testBit ∈ D (f i)) :=
    (seen_r (.const (tag c)) (.const 0) hf hl).not.congr (fun _ => not_congr stage_mem.symm)
  let budget (k n : ℕ) := fairHaar (D n) ≤ fairTestBudget k
  have possible (k : ℕ) : ∃ n, budget k n := by
    have hp : 0 < fairTestBudget k := pos_iff_ne_zero.mpr (pow_ne_zero _
      (ENNReal.inv_pos.mpr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).ne')
    obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds hp)).exists
    exact ⟨n,le_of_lt hn⟩
  have decideBudget : Check (tapeOracle x) (fun p => budget p.unpair.1 p.unpair.2) := by
    have hc' := (tiles_r (fun p : ℕ => (D p.unpair.2 : Tape → Prop))
      (ActualTotalRecursiveIn.right (O:=tapeOracle x)) (test (projR .left) .right)).2
    apply (Check.le (product hc' (twoPow (.sum .left (.const 1)))) (twoPow .right)).congr
    intro p
    have mass : fairHaar.real (D p.unpair.2) =
        ((tiles p.unpair.2 (D p.unpair.2)).card : ℝ) / 2^p.unpair.2 := by
      have u : (tiles p.unpair.2 (D p.unpair.2)).carrier = D p.unpair.2 :=
        Set.ext (tiles_mem (rd _) ·)
      exact (congrArg fairHaar.real u).symm.trans (tile_mass _ _)
    unfold budget
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (by unfold fairTestBudget; finiteness),
      ← measureReal_def,mass,fairTestBudget,ENNReal.toReal_pow,ENNReal.toReal_inv,
      ENNReal.toReal_ofNat,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    norm_cast
  have find {B : ℕ → ℕ → Prop}
      (d : Check (tapeOracle x) (fun p => B p.unpair.1 p.unpair.2)) (a : ∀ k, ∃ n, B k n) :
      ∃ j, ActualTotalRecursiveIn (tapeOracle x) j ∧ ∀ k, B k (j k) :=
    ⟨_,least_checked d a,fun k => Nat.find_spec (a k)⟩
  obtain ⟨j,comp,cost⟩ := find decideBudget possible
  obtain ⟨f,hf,hf'⟩ := RR.Prediction.guard
    (semi_check (test (comp.comp .left) .right)) (prefix_r .right (comp.comp .left))
  have ex (k : ℕ) : oracleEnumeratedLevel f k = D (j k) := by
    ext y
    simp only [oracleEnumeratedLevel,mem_ofPred_eq,hf',Function.comp_apply,Nat.unpair_pair,
      encode_injective.eq_iff]
    constructor
    · rintro ⟨i,w,⟨u,rfl⟩,v⟩
      rw [rawCylinder_at] at v
      exact rd _ _ _ (fun a ha => (PiNat.mem_cylinder_iff.mp v a ha).symm) u
    intro p
    obtain ⟨i,_,hi⟩ := bit_cover y (j k)
    refine ⟨i,tapePrefix i.testBit (j k),⟨rd _ _ _ (fun a ha => (hi a ha).symm) p,rfl⟩,?_⟩
    rw [rawCylinder_at]
    exact PiNat.mem_cylinder_iff.mpr fun a ha => (hi a ha).symm
  obtain ⟨k,hk⟩ := r f hf (fun k => by rw [ex]; exact cost k)
  rw [ex] at hk
  exact hk (mem_iInter.mp (eq.symm ▸ hz : z ∈ ⋂ n, D n) _)

/-- The universal test is open jointly in the oracle and the tested tape.
Use the same stage for all points of one basic rectangle. -/
theorem level_open (m : ℕ) :
    IsOpen {p : Tape × Tape | p.2 ∈ RR.Universal.level p.1 m} := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x,y⟩ hy
  obtain ⟨e,he⟩ := mem_iUnion.mp hy
  obtain ⟨n,hc,hs⟩ := mem_iUnion.mp he
  refine ⟨PiNat.cylinder x n ×ˢ PiNat.cylinder y n,?_,
    (PiNat.isOpen_cylinder _ _ _).prod (PiNat.isOpen_cylinder _ _ _),
    PiNat.self_mem_cylinder _ _,PiNat.self_mem_cylinder _ _⟩
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  refine mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨n,?_,seen_reads le_rfl y b
    (fun i hi => (PiNat.mem_cylinder_iff.mp hb i hi).symm) ?_⟩⟩
  · unfold RR.Universal.allowed
    rw [RR.Universal.stage_eq (PiNat.mem_cylinder_iff.mp ha)]
    exact hc
  rw [← stage_mem,RR.Universal.stage_eq (PiNat.mem_cylinder_iff.mp ha),stage_mem]
  exact hs

theorem level_missed (x : Tape) : ∃ r, r ∉ RR.Universal.level x 0 := by
  by_contra! h
  have t := RR.Universal.level_mass x 0
  rw [eq_univ_of_forall h,measure_univ,fairTestBudget,pow_one] at t
  exact (ENNReal.inv_lt_one.mpr (by norm_num : (1 : ℝ≥0∞) < 2)).not_ge t

abbrev Graph := Set (Tape × Tape × Tape)

/-- Restrict the compact graph to the closed set of admissible outer tapes. -/
def active (J : Graph) : Graph :=
  {p | p ∈ J ∧ p.2.1 ∉ RR.Universal.level p.1 0}

def projected (J : Graph) : Set (Tape × Tape) :=
  {p | ∃ r, (p.1,r,p.2) ∈ active J}

def attaining (J : Graph) : Set (Tape × Tape) :=
  {p | ((split p.1).1,p.2,(split p.1).2) ∈ active J}

theorem active_closed {J : Graph} (c : IsClosed J) : IsClosed (active J) :=
  c.inter ((level_open 0).isClosed_compl.preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))

theorem projected_closed {J : Graph} (c : IsClosed J) : IsClosed (projected J) := by
  have e : projected J = (fun p : Tape × Tape × Tape => (p.1,p.2.2)) '' active J := by
    ext ⟨x,z⟩
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨(x,r,z),hr,rfl⟩
    rintro ⟨⟨a,r,b⟩,h,e⟩
    change (a,b) = (x,z) at e
    cases e
    exact ⟨r,h⟩
  rw [e]
  exact ((active_closed c).isCompact.image
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).isClosed

theorem attaining_closed {J : Graph} (c : IsClosed J) : IsClosed (attaining J) :=
  (active_closed c).preimage
    (((continuous_fst.comp split_continuous).comp continuous_fst).prodMk
      (continuous_snd.prodMk ((continuous_snd.comp split_continuous).comp continuous_fst)))

def sectionAt (J : Graph) (x r : Tape) : Set Tape := {w | (x,r,w) ∈ J}

def unionAt (J : Graph) (x : Tape) := Prod.mk x ⁻¹' projected J

def winners (J : Graph) (x z : Tape) := Prod.mk (join (x,z)) ⁻¹' attaining J

theorem wins {J : Graph} {r : Tape} : r ∈ winners J x z ↔
    z ∈ sectionAt J x r ∧ r ∉ RR.Universal.level x 0 := by
  simp only [winners,mem_preimage,attaining,mem_ofPred_eq,split_join,active,sectionAt]

def base (J : Graph) := join (code (projected J),code (attaining J))

/-- The portion of van Lambalgen used for an individual attaining pair. -/
def SwapRandomness : Prop :=
  ∀ a b c : Tape, MartinLofRelative a b → MartinLofRelative (join (a,b)) c →
    MartinLofRelative a c ∧ MartinLofRelative (join (a,c)) b

theorem swap_of_one
    (h : ∀ a b c : Tape, MartinLofRelative a b → MartinLofRelative (join (a,b)) c →
      MartinLofRelative (join (a,c)) b) : SwapRandomness :=
  fun a b c r m =>
    ⟨fun g v => m g (recursive_oracle_mono (join_projects a b).1 v),h a b c r m⟩

/-- Select a true point. The section inputs need only hold at the fixed
base, but must hold for *every* outer tape there. The resulting attaining
class has strictly positive mass before any conull assertion is used. -/
theorem select {J : Graph} (c : IsClosed J) (h : ActualTuringLe (base J) x)
    (swap : SwapRandomness) (T : Tape → Tape → Tape) (m : Tape → Tape)
    (sections : ∀ r, ∃ w, Least (sectionAt J x r) w ∧
      MartinLofRelative (join (x,r)) w ∧ T r w = m r) :
    ∃ z, Least (unionAt J x) z ∧ ClosedOver x (unionAt J x) ∧ MartinLofRelative x z ∧
      ClosedOver (join (x,z)) (winners J x z) ∧ 0 < fairHaar (winners J x z) ∧
      ∀ r ∈ winners J x z, T r z = m r := by
  have p : ActualTuringLe (code (projected J)) x :=
    ActualTuringLe.trans (join_projects _ _).1 h
  have q : ActualTuringLe (code (attaining J)) x :=
    ActualTuringLe.trans (join_projects _ _).2 h
  have a : ClosedOver x (unionAt J x) := closed_section (projected_closed c) p
  have cl : IsClosed (unionAt J x) :=
    (projected_closed c).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r0,t0⟩ := level_missed x
  obtain ⟨z0,l0,_⟩ := sections r0
  obtain ⟨z,l⟩ := least_exists cl ⟨z0,r0,l0.1,t0⟩
  have b : ClosedOver (join (x,z)) (winners J x z) :=
    closed_section (attaining_closed c) (q.trans (join_projects _ _).1)
  have key (r : Tape) (v : r ∈ winners J x z) :
      MartinLofRelative (join (x,r)) z ∧ T r z = m r := by
    obtain ⟨zr,u⟩ := wins.mp v
    have ll : Least (sectionAt J x r) z :=
      ⟨zr,fun w hw => l.2 w ⟨r,hw,u⟩⟩
    obtain ⟨w,lw,rw,tw⟩ := sections r
    rw [ll.unique lw]
    exact ⟨rw,tw⟩
  obtain ⟨r,ur⟩ := l.1
  have v : r ∈ winners J x z := wins.mpr ur
  obtain ⟨rz,rr⟩ := swap x r z (RR.Universal.avoid (wins.mp v).2) (key r v).1
  exact ⟨z,l,a,rz,b,positive_of_random b v rr,fun r hr => (key r hr).2⟩

/-- Graph after pulling back the candidate scalar. Both expansions are
allowed, including at ties. -/
def pulled (K : Set (Tape × Tape)) (v : Tape × Tape → Tape)
    (val : Tape → ℝ) (ψ : Tape → ℝ → ℝ) : Graph :=
  {p | ∃ u, (v (p.1,p.2.1),u) ∈ K ∧ val u = ψ p.2.1 (val p.2.2)}

theorem pulled_closed {K : Set (Tape × Tape)} {v : Tape × Tape → Tape}
    {val : Tape → ℝ} {ψ : Tape → ℝ → ℝ} (ck : IsClosed K) (cv : Continuous v)
    (ca : Continuous val) (cp : Continuous (fun p : Tape × ℝ => ψ p.1 p.2)) :
    IsClosed (pulled K v val ψ) := by
  let U := {p : (Tape × Tape × Tape) × Tape |
    (v (p.1.1,p.1.2.1),p.2) ∈ K ∧ val p.2 = ψ p.1.2.1 (val p.1.2.2)}
  have c : IsClosed U :=
    (ck.preimage ((cv.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).comp continuous_fst))).prodMk continuous_snd)).inter
      (isClosed_eq (ca.comp continuous_snd) (cp.comp
        (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk
        (ca.comp ((continuous_snd.comp continuous_snd).comp continuous_fst)))))
  have e : pulled K v val ψ = Prod.fst '' U := by
    ext p
    constructor
    · rintro ⟨w,h⟩
      exact ⟨(p,w),h,rfl⟩
    rintro ⟨⟨p,w⟩,h,rfl⟩
    exact ⟨w,h⟩
  rw [e]
  exact (c.isCompact.image continuous_fst).isClosed

/-- A random scalar name cannot have a lexicographically earlier name
of the same value.  Thus a random preimage of the minimum is itself
the least member of the entire pulled-back section. -/
theorem pulled_minimum {K : Set (Tape × Tape)} {v : Tape × Tape → Tape}
    {val : Tape → ℝ} {ψ : Tape → ℝ → ℝ} {T : Tape → Tape → Tape} {r m : Tape}
    (mono : ∀ a b, toLex a ≤ toLex b → val a ≤ val b)
    (unique : ∀ a b : Tape, MartinLofRelative (join (x,r)) a → val a = val b → a = b)
    (strict : ∀ a b, val a < val b → ψ r (val a) < ψ r (val b))
    (rep : ∀ a, val (T r a) = ψ r (val a))
    (mn : Least (Prod.mk (v (x,r)) ⁻¹' K) m)
    (rand : MartinLofRelative (join (x,r)) m)
    (pre : ∃ w, MartinLofRelative (join (x,r)) w ∧ val m = ψ r (val w)) :
    ∃ w, Least (sectionAt (pulled K v val ψ) x r) w ∧
      MartinLofRelative (join (x,r)) w ∧ T r w = m := by
  obtain ⟨w,rw,ew⟩ := pre
  refine ⟨w,⟨⟨m,mn.1,ew⟩,?_⟩,rw,(unique _ _ rand (ew.trans (rep w).symm)).symm⟩
  rintro y ⟨u,hu,eq⟩
  by_contra! h
  have vlt : val y < val w :=
    (mono _ _ h.le).lt_of_ne (fun e => h.ne (congrArg toLex (unique w y rw e.symm).symm))
  have a := strict _ _ vlt
  rw [← eq,← ew] at a
  exact a.not_ge (mono _ _ (mn.2 u hu))

theorem dense_cell (meas : MeasurableSet S) (pos : 0 < fairHaar S) :
    ∃ p : Word, 99 / 100 < (conditioned p).real S := by
  by_contra! h
  refine pos.ne' (RR.Cells.small_of_local meas (c:=99 / 100) (by norm_num) (by norm_num) ?_)
  intro n v
  have u := h (tapePrefix v n)
  rw [conditioned_real,div_le_iff₀ (cell_pos _),rawCylinder_at,
    ← InvariantsUniversality.Chapter8.MissingMass.bitCylinder_center] at u
  exact u

/-- Success requires all answers of the indexed oracle expression to be
defined and binary. The relation tests those very answers. -/
def realizes (f : Tape) (P : Set (Tape × Tape)) (i : ℕ) : Set Tape :=
  {r | ∃ u, MatchesTape (exprAt i) (join (f,r)) u ∧ (r,u) ∈ P}

/-- A Borel default value is used only for checking measurability.
It is guarded by the full evaluation relation, including termination. -/
def readout (i : ℕ) (a : Tape) : Tape :=
  fun n => decide (Evaluates (tapeNat a) (exprAt i) n 1)

theorem readout_measurable (i : ℕ) : Measurable (readout i) := by
  apply Measurable.of_eval
  intro n
  have t : MeasurableSet {a | Evaluates (tapeNat a) (exprAt i) n 1} :=
    (evaluates_borel _ _ _).preimage tapeNat_continuous.measurable
  apply measurable_to_countable'
  intro v
  change MeasurableSet {a | readout i a n = v}
  cases v with
  | true => simpa [readout] using t
  | false => simpa [readout,Set.compl_ofPred] using t.compl

theorem readout_eq {i : ℕ} {a u : Tape} (h : MatchesTape (exprAt i) a u) : readout i a = u := by
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [readout,decide_eq_true_eq]
  constructor
  · intro p
    exact Bool.toNat_eq_one.mp (evaluates_unique (h n) p)
  intro e
  have hv := h n
  rw [e] at hv
  exact hv

theorem realizes_measurable (f : Tape) {P : Set (Tape × Tape)} (p : MeasurableSet P) (i : ℕ) :
    MeasurableSet (realizes f P i) := by
  let a (r : Tape) := join (f,r)
  let b (r : Tape) := readout i (a r)
  have ma : Measurable a := join_continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have mb : Measurable b := (readout_measurable i).comp ma
  have eq : realizes f P i = {r | MatchesTape (exprAt i) (a r) (b r)} ∩
      (fun r => (r,b r)) ⁻¹' P := by
    ext r
    constructor
    · rintro ⟨u,h,hu⟩
      have e : b r = u := readout_eq h
      change MatchesTape (exprAt i) (a r) (b r) ∧ (r,b r) ∈ P
      rw [e]
      exact ⟨h,hu⟩
    exact fun t => ⟨b r,t⟩
  rw [eq]
  exact (matchesTape_measurable _ _ ma mb _).inter (p.preimage (measurable_id.prodMk mb))

/-- Pick one program and one density cylinder *after* the actual positive
class has been found. There is no measurable selection of programs. -/
theorem choose_program {f : Tape} {P : Set (Tape × Tape)}
    (ms : MeasurableSet S) (pos : 0 < fairHaar S) (mp : MeasurableSet P)
    (ae : ∀ᵐ r ∂fairHaar, ∃ u, ActualTuringLe u (join (f,r)) ∧ (r,u) ∈ P) :
    ∃ (i : ℕ) (p : Word), 99 / 100 < (conditioned p).real (S ∩ realizes f P i) := by
  let D (i : ℕ) := S ∩ realizes f P i
  have sub : S ≤ᵐ[fairHaar] ⋃ i, D i := by
    filter_upwards [ae] with r h
    obtain ⟨u,h,p⟩ := h
    obtain ⟨e,v⟩ := (tape_compiler u _).mpr h
    intro rs
    exact mem_iUnion.mpr ⟨exprIndex e,rs,u,by rw [exprAt_index]; exact v,p⟩
  have a : ∃ i, 0 < fairHaar (D i) := by
    by_contra! d
    exact pos.ne' (measure_mono_ae sub |>.trans_eq
      (measure_iUnion_null (fun i => nonpos_iff_eq_zero.mp (d i))) |>.antisymm bot_le)
  obtain ⟨i,hi⟩ := a
  exact ⟨i,dense_cell (ms.inter (realizes_measurable f mp i)) hi⟩

/-- Assemble the true point and the density cylinder for a map on degrees.
The sole use of the adjoining identity is the almost-everywhere assertion
at the fixed base. Ordinary invariance is just substitution of equal degrees.
The candidate representative is existential and can vary with the tape. -/
theorem select_and_read {J : Graph} {f : Tape} (c : IsClosed J)
    (h : ActualTuringLe (base J) x) (swap : SwapRandomness)
    (T : Tape → Tape → Tape) (m : Tape → Tape)
    (sections : ∀ r, ∃ w, Least (sectionAt J x r) w ∧
      MartinLofRelative (join (x,r)) w ∧ T r w = m r)
    (H : ActualDegrees → ActualDegrees) (y : Tape → Tape)
    (eq : ∀ r, actualDegree (y r) = actualDegree (join (x,r)))
    (adjoin : ∀ᵐ r ∂fairHaar,
      H (actualDegree (join (x,r))) = actualDegree (join (f,r)))
    {P : Set (Tape × Tape)} (mp : MeasurableSet P)
    (choice : ∀ r, ∃ u, H (actualDegree (y r)) = actualDegree u ∧ (r,u) ∈ P) :
    ∃ (z : Tape) (i : ℕ) (p : Word),
      Least (unionAt J x) z ∧ ClosedOver x (unionAt J x) ∧ MartinLofRelative x z ∧
      99 / 100 < (conditioned p).real (winners J x z ∩ realizes f P i) ∧
      ∀ r ∈ winners J x z, T r z = m r := by
  obtain ⟨z,l,u,r,_,a,b⟩ := select c h swap T m sections
  have ms : MeasurableSet (winners J x z) :=
    (attaining_closed c).measurableSet.preimage (measurable_const.prodMk measurable_id)
  have ae : ∀ᵐ r ∂fairHaar, ∃ u, ActualTuringLe u (join (f,r)) ∧ (r,u) ∈ P := by
    filter_upwards [adjoin] with r e
    obtain ⟨w,hw,v⟩ := choice r
    rw [eq r,e] at hw
    exact ⟨w,((actualDegree_eq_iff _ _).mp hw).2,v⟩
  obtain ⟨i,p,t⟩ := choose_program ms a mp ae
  exact ⟨z,i,p,l,u,r,t,b⟩

/-- Use the closed family K itself, the high-input selection and the
fixed-coefficient pullback. Both tables in `base` and the selection
threshold `b` are independent of X. The scalar functions here take the
entire outer tape, so a coefficient projection can be composed in them. -/
theorem pullback_and_read
    {K : Set (Tape × Tape)} {v : Tape × Tape → Tape}
    {val : Tape → ℝ} {ψ : Tape → ℝ → ℝ} {T : Tape → Tape → Tape}
    {b f : Tape} {m y : Tape → Tape} {P : Set (Tape × Tape)}
    (H : ActualDegrees → ActualDegrees)
    (ck : IsClosed K) (cv : Continuous v)
    (ca : Continuous val) (cp : Continuous (fun p : Tape × ℝ => ψ p.1 p.2))
    (mono : ∀ a b, toLex a ≤ toLex b → val a ≤ val b)
    (unique : ∀ t a b : Tape, MartinLofRelative t a → val a = val b → a = b)
    (strict : ∀ r a b, val a < val b → ψ r (val a) < ψ r (val b))
    (rep : ∀ r a, val (T r a) = ψ r (val a))
    (pre : ∀ x r a, MartinLofRelative (join (x,r)) a →
      ∃ w, MartinLofRelative (join (x,r)) w ∧ val a = ψ r (val w))
    (swap : SwapRandomness)
    (sel : ∀ t, ActualTuringLe b t → Least (Prod.mk t ⁻¹' K) (m t) ∧
      MartinLofRelative t (m t) ∧ actualDegree (y t) = actualDegree t ∧
      ∃ u, H (actualDegree (y t)) = actualDegree u ∧ (t,u) ∈ P)
    (mp : MeasurableSet P)
    (h : ActualTuringLe (base (pulled K v val ψ)) x) (hx : ActualTuringLe b x)
    (codeEq : ∀ r, actualDegree (v (x,r)) = actualDegree (join (x,r)))
    (adjoin : ∀ᵐ r ∂fairHaar,
      H (actualDegree (join (x,r))) = actualDegree (join (f,r))) :
    ∃ (z : Tape) (i : ℕ) (p : Word),
      Least (unionAt (pulled K v val ψ) x) z ∧ ClosedOver x (unionAt (pulled K v val ψ) x) ∧
      MartinLofRelative x z ∧
      99 / 100 < (conditioned p).real (winners (pulled K v val ψ) x z ∩
        realizes f ((fun q : Tape × Tape => (v (x,q.1),q.2)) ⁻¹' P) i) ∧
      ∀ r ∈ winners (pulled K v val ψ) x z, T r z = m (v (x,r)) := by
  have u (r) : ActualTuringLe (join (x,r)) (v (x,r)) :=
    ((actualDegree_eq_iff _ _).mp (codeEq r)).2
  have selection (r) := sel (v (x,r)) ((hx.trans (join_projects x r).1).trans (u r))
  apply select_and_read (pulled_closed ck cv ca cp) h swap T (fun r => m (v (x,r))) _
    H (fun r => y (v (x,r))) (fun r => (selection r).2.2.1.trans (codeEq r)) adjoin
    (mp.preimage ((cv.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd)) (fun r => (selection r).2.2.2)
  intro r
  have rand : MartinLofRelative (join (x,r)) (m (v (x,r))) :=
    fun g d => (selection r).2.1 g (recursive_oracle_mono (u r) d)
  exact pulled_minimum mono (unique _) (strict r) (rep r) (selection r).1 rand (pre _ _ _ rand)

end
end FirstJump.Attainment
