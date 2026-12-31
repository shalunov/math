import LeastPredecessor.Search
open Set MeasureTheory Encodable
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder rawCylinder_closed)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode rawCylinder_at)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
namespace LeastPredecessor.Upper
noncomputable section
local notation "R" => ActualTotalRecursiveIn
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {O : Set (ℕ →. ℕ)} {A B G V S x y z : Tape} {c d e : Expr}
  {a b f g l m n i v w t h : ℕ → ℕ}

variable {k b w l t j q n u m h : ℕ}

theorem programs (x y : Tape) : ActualTuringLe y x ↔ ∃ i : ℕ, computes (exprAt i) x y := by
  rw [show ActualTuringLe y x ↔ ∃ i : ℕ, ∀ n a,
      Evaluates (tapeNat x) (exprAt i) n a ↔ a ∈ Part.some (tapeNat y n) from
      tape_evaluator_exact x (fun n => Part.some (tapeNat y n))]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,fun n => (hi n _).mpr (Part.mem_some_iff.mpr rfl)⟩
  rintro ⟨i,hi⟩
  refine ⟨i,fun n a => ?_⟩
  rw [Part.mem_some_iff]
  exact ⟨fun u => evaluates_unique u (hi n),fun eq => eq.symm ▸ hi n⟩

theorem address_once {i v : ℕ} (hj : address j u m) (hi : address i u v)
    (hm : Agree u G m.testBit) (hv : Agree u G v.testBit) : j = i := by
  have eq : m = v := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < u
    · exact (hm k hk).symm.trans (hv k hk)
    have le := Nat.pow_le_pow_right (n:=2) (by decide) (le_of_not_gt hk)
    rw [Nat.testBit_lt_two_pow (hj.1.trans_le le),Nat.testBit_lt_two_pow (hi.1.trans_le le)]
  exact Nat.add_right_cancel ((hj.2.symm.trans (congrArg (2^u + ·) eq)).trans hi.2)

/-- The sample predicate at the fixed reverse length and deadline, prior to
    taking a common forward bound. The output reals need not exist elsewhere. -/
def good (c d e : Expr) (A G : Tape) (b w l k h : ℕ) :=
  {z | z ∈ cell b w ∧ ∃ V S, computes d (input A G z) V ∧ computes e (input A G z) S ∧
    writes c (input A V S) h k G ∧ fairHaar (hit c (join (A,V)) k G) < fairTestBudget l}

/-- A search above τ succeeds from the fixed-deadline mass inequality of the
    manuscript. The successful cylinder may miss G. -/
theorem search_success (ha : address j u m) (hu : Agree u G m.testBit)
    (he : 9 * fairHaar.real (cell b w) <
      10 * fairHaar.real (good c d e A G b w (j+n) k h)) :
    ∃ p, first c d e A b w n j p ∧
      cell (stem p) (depth p) ⊆ cell m u ∧ (cell (stem p) (depth p)).Nonempty := by
  obtain ⟨a,_,hbit⟩ := bit_cover G k
  let q := request k a h
  have hq : width q = k := by simp [q,width,request]
  have ht : target q = a := by simp [q,target,request]
  have hd : deadline q = h := by simp [q,deadline,request]
  have hv : Agree (width q) G (target q).testBit := by
    rw [hq,ht]
    exact Agree.symm hbit
  have sub : good c d e A G b w (j+n) k h ⊆ ⋃ t, pieces c d e A G b w (j+n) q t := by
    rintro z ⟨hz,V,S,hv',hs,hw,hm⟩
    exact sample_certified hz hv' hs hv (by rwa [hq,hd]) (by rwa [hq])
  obtain ⟨p,hp⟩ := success_of_mass ha hu hv
    (he.trans_le (mul_le_mul_of_nonneg_left (measureReal_mono sub) (by norm_num)))
  obtain ⟨h₁,h₂⟩ := address_unique ha hp.1.1
  rw [h₁,h₂]
  exact ⟨p,hp,fun _ u => ((first_spec hp).1 _ u).1,_,Agree.refl _ _⟩

theorem Enumerated.isOpen {U : ℕ → Set Tape} (h : Enumerated B U) (n : ℕ) :
    IsOpen (U n) := by
  obtain ⟨f,_,e⟩ := h
  rw [← e]
  exact oracleEnumeratedLevel_open _ _

def upper (c d e : Expr) (A V : Tape) (b w : ℕ) :=
  level c (join (A,V)) (schedule c d e A b w)

theorem upper_ce (c d e : Expr) (A V : Tape) (b w : ℕ) :
    Enumerated (join (A,V)) (upper c d e A V b w) :=
  level_ce _ (schedule_listed c d e b w (join_projects A V).1)

theorem upper_mass (c d e : Expr) (A V : Tape) (b w n : ℕ) :
    fairHaar (upper c d e A V b w n) ≤ ((2:ℝ≥0∞)⁻¹)^n :=
  level_mass _ _ (schedule_unique _ _ _ _ _ _) _

theorem upper_test (c d e : Expr) (A V : Tape) (b w : ℕ) :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle (join (A,V))) f ∧
      ∀ n, oracleEnumeratedLevel f n = tail (upper c d e A V b w) n ∧
        fairHaar (oracleEnumeratedLevel f n) ≤ fairTestBudget n := by
  obtain ⟨f,hf,eq⟩ := tail_ce (upper_ce c d e A V b w)
  exact ⟨f,hf,fun n => ⟨eq n,by rw [eq]; exact tail_mass (upper_mass _ _ _ _ _ _ _) _⟩⟩

theorem upper_random (c d e : Expr) (b w : ℕ) (hr : MartinLofRelative (join (A,V)) S) :
    ∃ l, ∀ n ≥ l, S ∉ upper c d e A V b w n :=
  eventual_avoidance c (schedule_listed c d e b w (join_projects A V).1)
    (schedule_unique _ _ _ _ _ _) hr

/-- At every covering success, the same finite sample pieces work for all
    output reals of the fixed partial programs. -/
theorem cover_carries (hc : G ∈ cover c d e A b w n) :
    ∃ D : Set Tape, D ⊆ cell b w ∧ MeasurableSet D ∧
      9 * fairHaar.real (cell b w) < 10 * fairHaar.real D ∧
      ∀ z ∈ D, ∀ V S, computes d (input A G z) V → computes e (input A G z) S →
        S ∈ upper c d e A V b w n := by
  obtain ⟨j,p,hp,hg⟩ := hc
  refine ⟨pieces c d e A (stem p).testBit b w (j+n) (data p) (depth p),
    fun _ u => u.1,pieces_meas _ _ _ _ _ _ _ _ _ _,(first_spec hp).2,?_⟩
  intro z hz V S hv hs
  have hcert := cert_rectangle hz.2 (Agree.symm hg) (Agree.refl _ z)
  exact mem_iUnion.mpr ⟨j,data p,⟨p,hp,rfl⟩,hcert.sound hv hs⟩

end
end LeastPredecessor.Upper
