import NerveSupport

/-! Independent sampling on actual disjoint rows of one fair tape. -/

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

/-- Generic internal fair-measure obligations. These concern arbitrary M-coded
sets of reals and pairs of reals and contain no output or support conclusions. -/
structure InternalProbability (Z : TransitiveZF M) : Prop where
  proper : ¬ Full (M:=M) (fun _ => False)
  coded : ∃ w ∈ M, ∀ s ∈ M, s ⊆ (Re Z).set →
    (s ∈ w ↔ Full fun x : R M => real x.val ∈ s)
  sequence : ∀ {p : ℕ × R M → Prop}, D ((N Z).prod (Re Z)) p →
    (∀ i, Full (fun x => p (i,x))) → Full (fun x => ∀ i, p (i,x))
  bits : BitRule Z
  fubini : ∀ {p : R M × R M → Prop}, D ((Re Z).prod (Re Z)) p →
    ∀ i j : ℕ, i ≠ j → ((Full fun x => Full fun y => p (x,y)) ↔
      Full fun z => p (row Z i z,row Z j z))

theorem InternalProbability.rules (H : InternalProbability Z) : FairRules Z where
  proper := H.proper
  coded := H.coded
  sequence := H.sequence
  transpose := by
    intro p hp e
    have t := hp.comp (B:=(Re Z).prod (Re Z)) (r:=Prod.swap)
      ((V.snd _ _).pairing (V.fst _ _))
    exact (H.fubini t 1 0 (by decide)).mpr ((H.fubini hp 0 1 (by decide)).mp e)
  resample := by
    intro p hp s
    let e (n : ℕ) := Nat.pair (if n.unpair.1 ∈ s then 0 else 1) n
    have idn : Num (N Z) id := V.self _
    have ne : Num (N Z) e := (Num.ite (num_mem idn.left s) (Num.const 0) (Num.const 1)).pair idn
    have he : Function.Injective e := fun _ _ h => (Nat.pair_eq_pair.mp h).2
    have x := vmix (A:=(Re Z).prod (Re Z)) s (x:=Prod.fst) (y:=Prod.snd) (V.fst _ _) (V.snd _ _)
    have h := hp.comp (B:=(Re Z).prod (Re Z)) (r:=fun v => mix Z s v.1 v.2) x
    apply (H.fubini h 0 1 (by decide)).trans
    have em (z : R M) : mix Z s (row Z 0 z) (row Z 1 z) = extract Z e ne z := by
      apply Subtype.ext
      funext i
      change (if i.unpair.1 ∈ s then z.val (Nat.pair 0 i) else z.val (Nat.pair 1 i)) = z.val (e i)
      unfold e
      split <;> rfl
    simp only [em]
    exact H.bits e ne he p hp

variable {L : ListIndex Z I} {K : ListIndex Z J} {a : Base L} {F : Family L K}

def PairSamples (a : Base L) (F : Family L K) (j k : J) :=
  ∀ b ∈ M, (Full fun x => pair (out a F j x) (out a F k x) ∈ b) ↔
    Full fun z => pair (out a F j (row Z 0 z)) (out a F k (row Z 1 z)) ∈ b

theorem pair_samples_iff (H : InternalProbability Z) (j k : J) :
    PairSamples a F j k ↔ PairIndependent a F j k := by
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  have t := ((((observe a F j).coded.up (Re Z)).pairing
    ((observe a F k).coded.comp (B:=(Re Z).prod (Re Z)) (r:=Prod.snd)
      (V.snd _ _))).mem (V.const hb))
  exact iff_congr Iff.rfl (H.fubini t 0 1 (by decide)).symm

/-- A representative on the original sample, only required almost surely.
Its full indexed graph belongs to the model. -/
structure Representatives (a : Base L) (F : Family L K) where
  pick : J → R M → R M
  graph : V (K.box.prod (Re Z)) (fun p => real (pick p.1 p.2).val)
  correct : ∀ j, Full fun x => deg M (pick j x).val = out a F j x

theorem fresh_representatives (H : InternalProbability Z) (r : Representatives a F) :
    Full fun x => ∀ j, deg M (r.pick j (fresh K j x)).val = out a F j (fresh K j x) := by
  have j := V.fst K.box (Re Z)
  have r' := r.graph.comp (B:=K.box.prod (Re Z)) (r:=fun p => (p.1,fresh K p.1 p.2))
    (j.pairing (fresh_coded K))
  have h := (V.degree (x:=fun p : J × R M => r.pick p.1 (fresh K p.1 p.2)) r').eq
    (vout a F (x:=fun p : J × R M => fresh K p.1 p.2) (j:=Prod.fst) (fresh_coded K) j)
  apply full_indices (K:=K) H.rules h
  intro k
  have c := r.graph.comp (B:=Re Z) (r:=fun x => (k,x))
    ((V.const (K.box.mem k)).pairing (V.self _))
  have d := (V.degree (x:=r.pick k) c).eq (observe a F k).coded
  have idn : Num (N Z) id := V.self _
  have m := (Num.const (K.slot k + 1)).pair idn
  exact (H.bits _ m (fun _ _ e => (Nat.pair_eq_pair.mp e).2) _ d).mpr (r.correct k)

theorem representative_events (H : InternalProbability Z) (r : Representatives a F)
    (h : Independent a F) (b : U) (hb : b ∈ M) :
    (Full fun x => (vector a F x).val ∈ b) ↔
      Full fun z => vec K (fun j => deg M (r.pick j (fresh K j z)).val) ∈ b := by
  rw [h b hb]
  have e := fresh_representatives H r
  constructor
  · intro t
    apply (e.both Z t).mono
    intro z hz
    exact (congrArg (vec K) (funext hz.1)).symm ▸ hz.2
  · intro t
    apply (e.both Z t).mono
    intro z hz
    exact (congrArg (vec K) (funext hz.1)) ▸ hz.2

end IU223
