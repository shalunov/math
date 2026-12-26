import NerveProbability

/-! The numerical criteria use the actual fair outer value on internal
tapes, with the infimum taken over the model's Borel covers. -/

open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
noncomputable section
namespace IU223
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {M : U} {Z : TransitiveZF M} {α : Type*} {I J : Type} {A : Box Z α}
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_to)
open scoped ENNReal Classical
variable {L : ListIndex Z I} {K : ListIndex Z J} {a : Base L} {F : Family L K}

theorem tail_row {x y : R M} (e : Tail x.val y.val) (n : ℕ) :
    Tail (row Z n x).val (row Z n y).val := by
  obtain ⟨t,h⟩ := e
  exact ⟨t,fun k hk => h _ (hk.trans (Nat.right_le_pair n k))⟩

theorem tail_degree {x y : R M} (e : Tail x.val y.val) : deg M x.val = deg M y.val := by
  have m : rawXor x.val y.val ∈ masks := by
    obtain ⟨t,h⟩ := e
    refine ⟨t,fun i hi => ?_⟩
    simp [rawXor,h i hi]
  have t := actual_degree_finite_flip x.val _ m
  rw [rawXor_translate_to] at t
  apply ZFSet.ext
  intro z
  simp only [deg,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨r,hr,k⟩,rfl⟩
    exact ⟨⟨r,hr,k.trans t.symm⟩,rfl⟩
  · rintro ⟨⟨r,hr,k⟩,rfl⟩
    exact ⟨⟨r,hr,k.trans t⟩,rfl⟩

theorem tail_out (a : Base L) (F : Family L K) (j : J) {x y : R M}
    (e : Tail x.val y.val) : out a F j x = out a F j y := by
  have eq : draw a x = draw a y := by
    funext i
    apply tail_degree
    obtain ⟨t,h⟩ := tail_row (Z:=Z) (x:=x) (y:=y) e (L.slot i)
    refine ⟨2*t,fun n hn => ?_⟩
    change join ((a.a i).val,(row Z (L.slot i) x).val) n =
      join ((a.a i).val,(row Z (L.slot i) y).val) n
    simp only [join,h (n/2) (by omega)]
  unfold out
  rw [eq]

theorem test_stable (a : Base L) (F : Family L K) (b : U) :
    Stable fun x => (vector a F x).val ∈ b := by
  intro x y h
  have e : (vector a F x).val = (vector a F y).val :=
    congrArg (vec K) (funext fun j => tail_out a F j (x:=x) (y:=y) h)
  exact iff_of_eq (congrArg (fun w => w ∈ b) e)

def distribution (a : Base L) (F : Family L K) (b : ↥M) : ℝ≥0∞ :=
  mass fun x => (vector a F x).val ∈ b.val

def Cset (a : Base L) (F : Family L K) (j : J) : Set U :=
  {d | 0 < mass (fun x => degreeLE M d (out a F j x))}

def PairLaw (a : Base L) (F : Family L K) (j k : J) :=
  ∀ b ∈ M, (mass fun x => pair (out a F j x) (out a F k x) ∈ b) =
    mass fun z => pair (out a F j (row Z 0 z)) (out a F k (row Z 1 z)) ∈ b

def JointLaw (a : Base L) (F : Family L K) :=
  ∀ b ∈ M, (mass fun x => (vector a F x).val ∈ b) =
    mass fun z => vec K (fun j => out a F j (fresh K j z)) ∈ b

variable (H : InternalProbability Z) (B : BorelAccuracy Z)
include H B

theorem rate_constant (a : Base L) (F : Family L K) (j : J) (d : U) (hd : IsDeg M d) :
    constantLower a F j d ↔ d ∈ Cset a F j := by
  obtain ⟨r,rfl⟩ := hd
  simp only [constantLower,Cset,Set.mem_ofPred_eq,degreeLE_deg]
  exact positive_iff B H.rules (test (observe a F j) (x:=id) (d:=fun _ => r)
    (V.self (Re Z)) (V.const r.property)) (fun x y e => by
      rw [tail_out a F j (x:=x) (y:=y) e])

theorem distribution_law {I' : Type} {L' : ListIndex Z I'} {a' : Base L'} {F' : Family L' K}
    (e : distribution a F = distribution a' F') : law a F = law a' F' := by
  ext b
  apply and_congr_right
  intro hb
  exact (equal_mass B H.rules ((vvector a F).mem (V.const hb)) (test_stable a F b)
    ((vvector a' F').mem (V.const hb)) (test_stable a' F' b)).mp (congrFun e ⟨b,hb⟩)

theorem pair_rate (a : Base L) (F : Family L K) (j k : J) :
    PairLaw a F j k ↔ PairIndependent a F j k := by
  rw [← pair_samples_iff H]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  have x := (observe a F j).coded
  have y := (observe a F k).coded
  have u (n : ℕ) : V (Re Z) (fun z => real (row Z n z).val) :=
    vrow (x:=fun z : R M => z.val) (V.self _) (Num.const _)
  refine equal_mass B H.rules ((x.pairing y).mem (V.const hb)) ?_
    (((x.comp (r:=row Z 0) (u 0)).pairing (y.comp (r:=row Z 1) (u 1))).mem (V.const hb)) ?_
  · intro r s e
    change pair (out a F j r) (out a F k r) ∈ b ↔ pair (out a F j s) (out a F k s) ∈ b
    rw [tail_out a F j (x:=r) (y:=s) e,tail_out a F k (x:=r) (y:=s) e]
  · intro r s e
    have v (l : J) (n : ℕ) := tail_out a F l (x:=row Z n r) (y:=row Z n s)
      (tail_row (x:=r) (y:=s) e n)
    exact iff_of_eq (congrArg (fun w => w ∈ b) (congrArg₂ pair (v j 0) (v k 1)))

theorem joint_rate (a : Base L) (F : Family L K) :
    JointLaw a F ↔ Independent a F := by
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  have v := (fresh_coded K).comp (B:=(Re Z).prod K.box) (r:=Prod.swap)
    ((V.snd _ _).pairing (V.fst _ _))
  have t := vout a F (x:=fun p : R M × J => fresh K p.2 p.1) (j:=Prod.snd) v (V.snd _ _)
  have k := vvec K (b:=fun x j => out a F j (fresh K j x)) t (fun _ j => out_deg a F j _)
  refine equal_mass B H.rules ((vvector a F).mem (V.const hb)) (test_stable a F b)
    (k.mem (V.const hb)) ?_
  intro x y e
  have u (j : J) := tail_out a F j (x:=fresh K j x) (y:=fresh K j y)
    (tail_row (Z:=Z) (x:=x) (y:=y) e (K.slot j + 1))
  exact iff_of_eq (congrArg (fun w => w ∈ b) (congrArg (vec K) (funext u)))

end IU223
