import FirstJump.OpenCover
import RR.Approximation
import RR.Closure

/-! The one oracle coding all open sublevels is chosen from the family of
estimates. In particular it cannot depend on x, f, z, or any chosen selector. -/
open Set Encodable
open InvariantsUniversality.JPCube (exists_prefix)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape tapePrefix rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Enum RR.Transport
namespace FirstJump.Recovery
noncomputable section
open scoped Classical

/-- Tag 0 asks for a bit answer. Tag 1 asks if a whole cylinder is excluded. -/
def probe (j : ℕ) : Set Tape :=
  if j.unpair.1 = 0 then {w | (w j.unpair.2.unpair.1).toNat ≠ j.unpair.2.unpair.2}
  else PiNat.cylinder j.unpair.2.unpair.1.testBit j.unpair.2.unpair.2

theorem probe_closed (j : ℕ) : IsClosed (probe j) := by
  unfold probe
  split
  · exact (isClosed_discrete {b : Bool | b.toNat ≠ j.unpair.2.unpair.2}).preimage
      (continuous_apply j.unpair.2.unpair.1 : Continuous (fun w : Tape => w j.unpair.2.unpair.1))
  rw [PiNat.cylinder_eq_pi]
  exact isClosed_set_pi (fun _ _ => isClosed_singleton)

def search (p : ℕ) (X : Record) (j : ℕ) : Prop :=
  ∃ m, Nat.pair 0 (Nat.pair (Nat.pair (Nat.pair p j) m) 1) ∈ X ∧
    ∀ i ∈ mask m, Nat.pair 1 i ∈ X

theorem search_test (p : ℕ) : Test (search p) := by
  unfold search
  apply test_ex
  apply Test.and (test_mem fun _ =>
    .pair (.const 0) (.pair (.pair (.pair (.const p) .left) .right) (.const 1)))
  apply Test.small _ (fun _ => .right)
  exact test_mem fun _ => .pair (.const 1) .right

namespace Estimates
variable (A : Estimates)

/-- All true finite inclusions, including those with a false antecedent. -/
def entry (p j m : ℕ) :=
  ∀ y : Tape, ∀ Z : Record, mask m ⊆ columns (graph y) Z →
    ∀ w ∈ A.strip p ∩ probe j, ∃ k ∈ Z, (y,w) ∈ A.below p k

def code : Tape := fun k =>
  decide (A.entry k.unpair.1.unpair.1 k.unpair.1.unpair.2 k.unpair.2)

def inputs (x : Tape) (O : ℕ → ℝ) : Record :=
  columns (graph A.code) (columns (graph x) (trace O))

theorem correct (p j : ℕ) (x : Tape) (O : ℕ → ℝ) :
    search p (A.inputs x O) j ↔ ∀ w ∈ probe j, w ∉ A.candidates p x O := by
  have e (m : ℕ) :
      Nat.pair 0 (Nat.pair (Nat.pair (Nat.pair p j) m) 1) ∈ A.inputs x O ↔
        A.entry p j m := by
    rw [inputs,col_zero,graph_pair,eq_comm]
    simp [tapeNat,code]
  constructor
  · rintro ⟨m,u,l⟩ w hw h
    have sub : mask m ⊆ columns (graph x) (trace O) := fun i hi =>
      (col_one _ _ _).mp (l _ hi)
    exact (A.exclusion h.1).mpr ((e m).mp u x (trace O) sub w ⟨h.1,hw⟩) h
  intro h
  obtain ⟨n,D,d,c⟩ := A.finite_cover (probe_closed j) h
  let a (i : ℕ) := Nat.pair 0 (Nat.pair i (tapeNat x i))
  let b := Nat.pair 1
  obtain ⟨m,hm⟩ := finite_mask ((Finset.range n).image a ∪ D.image b)
  refine ⟨m, (e m).mpr ?_, ?_⟩
  · intro y Z sub w hw
    rw [hm] at sub
    have same : y ∈ PiNat.cylinder x n := by
      apply PiNat.mem_cylinder_iff.mpr
      intro i hi
      have v : a i ∈ columns (graph y) Z :=
        sub (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨i,Finset.mem_range.mpr hi,rfl⟩)))
      exact (RR.Prediction.same_bit ((graph_pair _ _ _).mp ((col_zero _ _ _).mp v))).symm
    obtain ⟨k,hk,hb⟩ := c y same w hw
    exact ⟨k,(col_one _ _ _).mp (sub (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image.mpr ⟨k,hk,rfl⟩)))),hb⟩
  rw [hm]
  intro i hi
  apply (col_one _ _ _).mpr
  rcases Finset.mem_union.mp hi with l | r
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp l
    exact (col_zero _ _ _).mpr ((graph_pair _ _ _).mpr rfl)
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp r
  exact (col_one _ _ _).mpr (d hv)

def excluded (p : ℕ) (x : Tape) (O : ℕ → ℝ) : Record :=
  {j | ∀ w ∈ probe j, w ∉ A.candidates p x O}

theorem excluded_reduces {x f : Tape} {O : ℕ → ℝ} (p : ℕ)
    (base : ActualTuringLe A.code x) (obs : Reduces (trace O) (graph f)) :
    Reduces (A.excluded p x O) (graph (join (x,f))) := by
  have l := (graph_iff _ _).mpr (join_projects x f).1
  have r := (graph_iff _ _).mpr (join_projects x f).2
  have a : Reduces (A.inputs x O) (graph (join (x,f))) :=
    col_pair (((graph_iff _ _).mpr base).trans l) (col_pair l (obs.trans r))
  exact Reduces.trans ⟨_,search_test p,Set.ext fun j => A.correct p j x O⟩ a

theorem effectively_closed {p : ℕ} {x f : Tape} {O : ℕ → ℝ}
    (base : ActualTuringLe A.code x) (obs : Reduces (trace O) (graph f)) :
    ∃ g : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle (join (x,f))) g ∧
      oracleEnumeratedLevel g 0 = (A.candidates p x O)ᶜ := by
  obtain ⟨G,t,e⟩ := A.excluded_reduces p base obs
  have d := t.2 _ _ (graph_ce (join (x,f)))
  rw [e] at d
  let Q (i : ℕ) := Nat.pair 1 i.unpair.2 ∈ A.excluded p x O
  have u : Semi (tapeOracle (join (x,f))) Q :=
    d.read (.const 0) (.pair (.const 1) .right)
  obtain ⟨g,a,m⟩ := RR.Prediction.guard u (prefix_r (projL .right) (projR .right))
  refine ⟨g,a,?_⟩
  ext w
  simp only [oracleEnumeratedLevel,mem_ofPred_eq,m,Q,Nat.unpair_pair,encode_injective.eq_iff,
    Set.mem_compl_iff,excluded,probe,one_ne_zero,ite_false]
  constructor
  · rintro ⟨i,b,⟨h,rfl⟩,v⟩
    rw [rawCylinder_at] at v
    exact h _ v
  intro hw
  obtain ⟨n,_,h⟩ := exists_prefix (A.closed_candidates p x O).isOpen_compl hw 0
  obtain ⟨u,_,b⟩ := bit_cover w n
  have e' : PiNat.cylinder u.testBit n = PiNat.cylinder w n :=
    PiNat.mem_cylinder_iff_eq.mp (PiNat.mem_cylinder_iff.mpr b)
  refine ⟨Nat.pair u n,tapePrefix u.testBit n,?_,?_⟩
  · simp only [Nat.unpair_pair,e',and_true]
    exact fun _ hy => h hy
  rw [rawCylinder_at,e']
  exact PiNat.self_mem_cylinder _ _

theorem compute {p : ℕ} {x z f : Tape} {O : ℕ → ℝ}
    (base : ActualTuringLe A.code x) (obs : Reduces (trace O) (graph f))
    (uniq : A.candidates p x O = {z}) : ActualTuringLe z (join (x,f)) := by
  apply (graph_iff _ _).mp
  refine Reduces.trans (Y := A.excluded p x O) ⟨_,
    test_mem (fun _ => .pair (.const 0) .id), ?_⟩ (A.excluded_reduces p base obs)
  ext k
  simp only [excluded,mem_ofPred_eq,probe,Nat.unpair_pair,ite_true,uniq,mem_singleton_iff,
    graph,tapeNat]
  constructor
  · intro h
    exact (Classical.byContradiction fun u => h z u rfl).symm
  rintro h w hw rfl
  exact hw h.symm

theorem jump_of_observations {p : ℕ} {x f z : Tape} {O : ℕ → ℝ}
    (base : ActualTuringLe A.code x) (obs : Reduces (trace O) (graph f))
    (dom : ActualTuringLe x f) (complete : ActualTuringLe (jumpTape x) (join (x,z)))
    (hz : z ∈ A.strip p)
    (bound : ∀ j, O j ≤ A.score p j (x,z) + 2/100)
    (matchAt : ℕ → ℕ → Prop)
    (hit : ∀ n, ∃ j, matchAt n j ∧ 9/10 < O j)
    (separate : ∀ w ∈ A.strip p, w ≠ z →
      ∃ n, ∀ j, matchAt n j → A.score p j (x,w) < 1/10) :
    ActualTuringLe (jumpTape x) f := by
  have single := A.singleton hz bound matchAt hit separate
  have l := A.compute base obs single
  exact complete.trans (join_upper dom (l.trans (join_upper dom (ActualTuringLe.refl _))))

end Estimates
end
end FirstJump.Recovery
