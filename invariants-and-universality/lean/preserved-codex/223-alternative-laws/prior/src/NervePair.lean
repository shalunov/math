import NerveSimultaneous

/-! Two independent draws of the original input. Every test is a set in M. -/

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
variable {L : ListIndex Z I} {K : ListIndex Z J} {a : Base L} {F : Family L K}
variable {S : J → Finset I}

def PairIndependent (a : Base L) (F : Family L K) (j k : J) :=
  ∀ b ∈ M, (Full fun x => pair (out a F j x) (out a F k x) ∈ b) ↔
    Full fun x => Full fun y => pair (out a F j x) (out a F k y) ∈ b

theorem mix_other {s : Finset ℕ} {i : ℕ} (hi : i ∉ s) (x y : R M) :
    row Z i (mix Z s x y) = row Z i y := by
  apply Subtype.ext
  funext k
  simp [row,rowTape,mix,splice,hi]

variable (Q : FairRules Z)
include Q

theorem disjoint_independent (sup : Supports a F S) {j k : J} (dis : Disjoint (S j) (S k)) :
    PairIndependent a F j k := by
  intro b hb
  let f := observe a F j
  let g := observe a F k
  let s := slots L (S j)
  have h := (f.coded.pairing g.coded).mem (V.const hb)
  have eq₁ := factor_mix f Q (sup.factors j)
  obtain ⟨p,cp,hp,e⟩ := sup.factors k
  have eq₂ : Full (fun x => Full fun y => g.val y = g.val (mix Z s x y)) := by
    apply ((Q.resample cp s).mpr hp).mono
    intro x hx
    apply (hp.both Z hx).mono
    intro y hy
    apply e _ _ hy.1 hy.2
    intro n hn
    apply Eq.symm
    apply mix_other
    intro hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨l,hl,u⟩ := Finset.mem_image.mp hm
    exact Finset.disjoint_left.mp dis (L.embed u ▸ hl) hi
  change Full (fun x => pair (f.val x) (g.val x) ∈ b) ↔
    Full (fun x => Full fun y => pair (f.val x) (g.val y) ∈ b)
  rw [← Q.resample h s]
  have keep := eq₁.both Z eq₂
  constructor
  · intro t
    apply (keep.both Z t).mono
    intro x hx
    apply ((hx.1.1.both Z hx.1.2).both Z hx.2).mono
    intro y hy
    exact (congrArg₂ pair hy.1.1 hy.1.2).symm ▸ hy.2
  · intro t
    apply (keep.both Z t).mono
    intro x hx
    apply ((hx.1.1.both Z hx.1.2).both Z hx.2).mono
    intro y hy
    exact (congrArg₂ pair hy.1.1 hy.1.2) ▸ hy.2

theorem frozen_right (a : Base L) (F : Family L K) (k : J) {d : U} (hd : IsDeg M d) :
    Full fun y => ∀ r : R M, lower r d → lower r (out a F k y) →
      Positive (fun z => lower r (out a F k z)) := by
  have r := V.fst (Re Z) (Re Z)
  have j := V.const (A:=(Re Z).prod (Re Z)) (K.box.mem k)
  have t := test (observe a F k) (x:=Prod.snd) (d:=Prod.fst) (V.snd _ _) r
  have u := dpositive a F Q (j:=fun _ => k) (r:=Prod.fst) j r
  apply full_lower Q (t.imp u) hd
  intro x _
  by_cases hx : Positive (fun z => lower x (out a F k z))
  · exact full_of_all Z fun _ _ => hx
  exact (not_not.mp hx).mono fun _ hn ht => (hn ht).elim

theorem independent_disjoint (sup : Supports a F S) {j k : J} (e : PairIndependent a F j k) :
    Disjoint (S j) (S k) := by
  let B := (degrees Z).prod (degrees Z)
  let p (x y : U) := ∀ r : R M, lower r x → lower r y → Positive (fun z => lower r (out a F k z))
  have d : D B (fun v => p (deg M v.1.val) (deg M v.2.val)) := by
    have r := V.snd B (Re Z)
    have x := (V.fst (degrees Z) (degrees Z)).up (Re Z)
    have y := (V.snd (degrees Z) (degrees Z)).up (Re Z)
    exact D.each (Re Z) ((dlower (r:=Prod.snd) r x).imp
      ((dlower (r:=Prod.snd) r y).imp
        (dpositive a F Q (r:=Prod.snd) (j:=fun _ => k) (V.const (K.box.mem k)) r)))
  obtain ⟨b,hb,t⟩ := d
  have testb (x y : R M) : pair (out a F j x) (out a F k y) ∈ b ↔
      p (out a F j x) (out a F k y) := by
    obtain ⟨v,hv⟩ := out_deg a F j x
    obtain ⟨w,hw⟩ := out_deg a F k y
    rw [hv,hw]
    exact t (v,w)
  have pass := (e b hb).mpr (full_of_all Z fun x =>
    (frozen_right Q a F k (out_deg a F j x)).mono fun y h => (testb x y).mpr h)
  apply Finset.disjoint_left.mpr
  intro i hi hk
  have h := ((pass.both Z (sup.computes j)).both Z (sup.computes k)).both Z
    (shared_not_constant a F Q i k)
  obtain ⟨x,⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := full_nonempty Q h
  exact h₄ ((testb x x).mp h₁ _ ((h₂ i).mp hi) ((h₃ i).mp hk))

theorem pair_iff (sup : Supports a F S) (j k : J) :
    PairIndependent a F j k ↔ Disjoint (S j) (S k) :=
  ⟨independent_disjoint Q sup,disjoint_independent Q sup⟩

end IU223
