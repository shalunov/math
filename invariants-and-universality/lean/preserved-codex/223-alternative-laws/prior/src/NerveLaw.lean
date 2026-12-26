import NerveCriterion

/-! Events about the nerve as actual model subsets of the vector space.
Everything here uses all internal tests, with no cylinder restriction. -/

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
open scoped Classical
variable {L : ListIndex Z I} {K : ListIndex Z J}

abbrev Graphs (K : ListIndex Z J) := Sub M (K.box.prod (degrees Z)).set
abbrev GB (K : ListIndex Z J) := (K.box.prod (degrees Z)).sub

def carries (K : ListIndex Z J) (b : Graphs K) (j : J) (r : R M) :=
  ∃ y : R M, pair (K.box.c j) (deg M y.val) ∈ b.val ∧ ActualTuringLe r.val y.val

theorem dcarries {b : α → Graphs K} {j : α → J} {r : α → R M}
    (hb : V A (fun p => (b p).val)) (hj : V A (fun p => K.box.c (j p)))
    (hr : V A (fun p => real (r p).val)) :
    D A (fun p => carries K (b p) (j p) (r p)) := by
  apply D.ex (Re Z)
  have t := V.snd A (Re Z)
  exact (((hj.up _).pairing (V.degree (x:=Prod.snd) t)).mem (hb.up _)).and
    (D.turing (x:=fun p => (r p.1).val) (p:=Prod.snd) (hr.up _) t)

variable (a : Base L) (F : Family L K)

theorem vvector : V (Re Z) (fun x => vec K (fun j => out a F j x)) :=
  vvec K (vout a F (x:=Prod.fst) (j:=Prod.snd) (V.fst _ _) (V.snd _ _))
    fun x j => out_deg a F j x

def vector (x : R M) : Graphs K :=
  ⟨vec K (fun j => out a F j x),(vvector a F).memM x,by
    intro z h
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp h
    obtain ⟨r,e⟩ := out_deg a F j x
    exact ((K.box.prod (degrees Z)).spec _).mpr ⟨(j,r),congrArg (pair (K.box.c j)) e.symm⟩⟩

theorem vector_test (x : R M) (j : J) (r : R M) :
    carries K (vector a F x) j r ↔ lower r (out a F j x) := by
  change (∃ y : R M, pair (K.box.c j) (deg M y.val) ∈ vec K _ ∧ _) ↔ _
  simp only [vec_mem]
  constructor
  · rintro ⟨y,h,t⟩
    rw [h,lower_deg]
    exact t
  · intro h
    obtain ⟨y,e⟩ := out_deg a F j x
    rw [e,lower_deg] at h
    exact ⟨y,e,h⟩

/-- The law is its complete collection of probability-one internal events.
A test is a set in M, evaluated on the graph of the actual degree vector. -/
def law : Set U :=
  {b | b ∈ M ∧ Full (fun x => (vector a F x).val ∈ b)}

def read (u : Finset J) (b : Graphs K) : Prop :=
  ∃ r : R M, (∀ j ∈ u, carries K b j r) ∧
    ¬ ∀ j ∈ u, Positive (fun x => lower r (out a F j x))

theorem read_vector (u : Finset J) (x : R M) :
    read a F u (vector a F x) ↔ Witness a F u x := by
  simp only [read,vector_test]
  constructor
  · rintro ⟨r,h,k⟩
    refine ⟨deg M r.val,(degrees Z).mem r,⟨r,rfl⟩,?_⟩
    simp only [constantLower,degreeLE_deg]
    exact ⟨h,k⟩
  · rintro ⟨_,_,⟨r,rfl⟩,h,k⟩
    simp only [constantLower,degreeLE_deg] at h k
    exact ⟨r,h,k⟩

variable (Q : FairRules Z)
include Q

theorem dpositive {j : α → J} {r : α → R M}
    (hj : V A (fun p => K.box.c (j p))) (hr : V A (fun p => real (r p).val)) :
    D A (fun p => Positive (fun x => lower (r p) (out a F (j p) x))) :=
  (Q.sections (p:=fun p => ¬ lower (r p.1) (out a F (j p.1) p.2))
    (dlower (r:=fun p => r p.1) (hr.up _)
      (vout a F (x:=Prod.snd) (j:=fun p => j p.1) (V.snd _ _) (hj.up _))).not).not

theorem dread {u : α → Finset J} {b : α → Graphs K}
    (hu : D (A.prod K.box) (fun p => p.2 ∈ u p.1))
    (hb : V A (fun p => (b p).val)) :
    D A (fun p => read a F (u p) (b p)) := by
  let B := A.prod (Re Z)
  have r := (V.snd A (Re Z)).up K.box
  have j := V.snd B K.box
  have hk := hu.comp (B:=B.prod K.box) (r:=fun p => (p.1.1,p.2))
    (((V.fst A (Re Z)).up K.box).pairing j)
  have hl := dcarries (K:=K) (b:=fun p : (α × R M) × J => b p.1.1)
    (j:=Prod.snd) (r:=fun p => p.1.2) ((hb.up _).up _) j r
  have hp := dpositive a F Q (A:=B.prod K.box) (j:=Prod.snd) (r:=fun p : (α × R M) × J => p.1.2) j r
  exact D.some (Re Z) ((D.each K.box (hk.imp hl)).and (D.each K.box (hk.imp hp)).not)

omit Q in
theorem dfinite {j : α → J} (h : V A (fun p => K.box.c (j p))) (u : Finset J) :
    D A (fun p => j p ∈ u) := by
  induction u using Finset.induction_on with
  | empty => exact (h.eq h).not.congr (by simp)
  | insert k s _ ih =>
    apply ((h.eq (V.const (K.box.mem k))).or ih).congr
    intro p
    simp only [K.inj.eq_iff,Finset.mem_insert]

variable {a F} {I' : Type} {L' : ListIndex Z I'} {a' : Base L'} {F' : Family L' K}

omit Q in
theorem same_event (e : law a F = law a' F') {p : Graphs K → Prop} (hp : D (GB K) p) :
    Full (fun x => p (vector a F x)) ↔ Full (fun x => p (vector a' F' x)) := by
  obtain ⟨b,hb,t⟩ := hp
  have h : b ∈ law a F ↔ b ∈ law a' F' := by rw [e]
  change (b ∈ M ∧ Full fun x => (GB K).c (vector a F x) ∈ b) ↔
    (b ∈ M ∧ Full fun x => (GB K).c (vector a' F' x) ∈ b) at h
  simpa only [t,hb,true_and] using h

omit Q in
theorem same_positive (e : law a F = law a' F') (j : J) (r : R M) :
    Positive (fun x => lower r (out a F j x)) ↔ Positive (fun x => lower r (out a' F' j x)) := by
  have p := dcarries (A:=GB K) (K:=K) (b:=fun p : Graphs K => p) (j:=fun _ => j) (r:=fun _ => r)
    (V.self (GB K)) (V.const (K.box.mem j)) (V.const r.property)
  simpa only [id_eq,vector_test,Positive] using not_congr (same_event e p.not)

theorem from_law {S : J → Finset I} (sup : Supports a F S) (u : Finset J) (h : u.Nonempty) :
    Hit S u ↔ Full (fun x => read a F u (vector a F x)) := by
  simp only [read_vector]
  have v := finite_criterion Q sup u h
  constructor
  · exact fun a₀ => v.mono fun _ e => e.mp a₀
  · intro w
    obtain ⟨_,t,b⟩ := full_nonempty Q (v.both Z w)
    exact t.mpr b

theorem same_nerve {S : J → Finset I} {T : J → Finset I'} (sup : Supports a F S)
    (sup' : Supports a' F' T) (e : law a F = law a' F') (u : Finset J) (h : u.Nonempty) :
    Hit S u ↔ Hit T u := by
  have r := dread a F Q (A:=GB K) (u:=fun _ => u) (b:=fun p : Graphs K => p)
    (dfinite (K:=K) (j:=Prod.snd) (V.snd (GB K) K.box) u) (V.self (GB K))
  rw [from_law Q sup u h,from_law Q sup' u h,same_event e r]
  simp only [read,same_positive e]

end IU223
