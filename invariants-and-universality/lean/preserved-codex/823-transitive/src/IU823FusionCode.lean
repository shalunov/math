import IU823Counter
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
variable {n m : α → ℕ}
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
set_option maxHeartbeats 260000
set_option maxRecDepth 2048
universe k
variable {δ : Type k} {o f g h : δ → Baire}

set_option maxHeartbeats 850000
open Fusion

theorem C.pad (hq : C o f) (hk : C o g) :
    C o (fun a i => Fusion.pad (f a i) (g a i)) := by
  have w := hq.push (C.kon 0)
  unfold Fusion.pad
  apply C.tab (w.size.sub hk)
  exact (w.ap C.id.left).get ((hk.ap C.id.left).add C.id.right)

theorem C.grow {s : δ → Baire} (hs : C o s) (ht : C o f) (hq : C o g) :
    C o (fun a i => Fusion.grow (s a) (f a i) (g a i)) := by
  have z := ht.right
  have m := (hq.pad z.left).pair z.right.bool
  exact (hq.push (C.kon 0)).cat (hs.ap (ht.left.push m)).block

theorem C.pool {s : δ → Baire} (hs : C o s) (ht : C o f) :
    C o (fun a i => Fusion.pool (s a) (f a i)) :=
  C.loop (s:=fun a _ => Fusion.grow (s a)) ht
    (hs.ap (C.kon 0)).block (hs.grow C.id.right.left C.id.right.right)

theorem C.common {s : δ → Baire} (hs : C o s) :
    C o (fun a => bit (Fusion.common (s a))) :=
  ((hs.pool C.id.succ).get C.id).bool

theorem C.advance {s : δ → Baire} {b : δ → Tape} (hs : C o s)
    (hb : C o (fun a => bit (b a))) (hi : C o f) (hu : C o g) :
    C o (fun a i => Fusion.advance (s a) (b a) (f a i) (g a i)) := by
  have u := hu.left.push (hs.ap hu.left)
  have v := hb.ap hi
  have j := u.pair (hu.right.pair v)
  have m := ((hs.pool j).pad hu.right).pair v
  exact (u.push m).pair (hs.pool j.succ).size

theorem C.counter {s : δ → Baire} {b : δ → Tape} (hs : C o s)
    (hb : C o (fun a => bit (b a))) :
    C o (fun a => IU823.run (histN (s a) (b a))) := by
  have e : C o (fun a => traceN (s a) (b a)) :=
    C.loop (s:=fun a _ => Fusion.advance (s a) (b a)) C.id
      ((C.kon 0).pair (hs.ap (C.kon 0)).block.size)
      (hs.advance (b:=b) hb C.id.right.left C.id.right.right)
  exact e.left.run

theorem seqPair (Z : TransitiveZF M) {s t : Baire}
    (hs : seqCode s ∈ M) (ht : seqCode t ∈ M) :
    seqCode (fun i => Nat.pair (s i) (t i)) ∈ M := by
  have j := Num.last (N Z)
  have u := (V.const hs).read (x:=fun _ => s) j
  have v := (V.const ht).read (x:=fun _ => t) j
  exact (V.seq (A:=N Z) (x:=fun _ i => Nat.pair (s i) (t i)) (u.pair v)).memM 0

theorem counter_mem (Z : TransitiveZF M) {s : Baire} (hs : seqCode s ∈ M) (b : R M) :
    seqCode (run (histN s b.val)) ∈ M := by
  let p : Baire := fun i => Nat.pair (s i) (bit b.val i)
  have hp : seqCode p ∈ M := seqPair Z hs (seq_bit Z b.property)
  have u := C.self (fun _ : ℕ => p)
  have cs : Can p s := u.left.congr (by intro a i; simp only [p,Nat.unpair_pair])
  have cb : Can p (bit b.val) := u.right.congr (by intro a i; simp only [p,Nat.unpair_pair])
  exact Can.mem (cs.counter (b:=fun _ => b.val) cb) Z hp

theorem no_I (Z : TransitiveZF M) (I : R M → U)
    (heventual : ∀ r : R M, ∃ b : R M, ∀ x : R M,
      ActualTuringLe b.val x.val → deg M r.val ∈ I x)
    (s : Baire) (hs : seqCode s ∈ M)
    (win : ∀ p : Baire, seqCode p ∈ M → Follows s 0 p → bad M I p) : False := by
  have hc : Can s (bit (common s)) := (C.self _).common
  let r : R M := ⟨common s,hc.real Z hs⟩
  obtain ⟨b,hb⟩ := heventual r
  obtain ⟨x,le,hn⟩ := win _ (counter_mem Z hs b) ((rounds s b.val).followI (fun _ => rfl))
  rw [given] at le
  rw [fused] at hn
  exact hn (hb x le)

end IU823
