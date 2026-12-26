import IU823Boards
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
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
universe k
variable {δ : Type k} {o f g h : δ → Baire}

open Boards

theorem C.fill {x : δ → Tape} (hx : C o (fun a => bit (x a))) (hf : C o f) (hg : C o g) :
    C o (fun a i => Boards.fill (x a) (f a i) (g a i)) := by
  unfold Boards.fill
  apply C.tab (hg.size.sub hf.size)
  have pos := (hf.size.ap C.id.left).add C.id.right
  have v := ((hg.ap C.id.left).get pos).bool
  exact C.xor (x:=fun a i => x a (IU823.size (f a i.unpair.1) + i.unpair.2))
    (y:=fun a i => bitsOf (g a i.unpair.1) (IU823.size (f a i.unpair.1) + i.unpair.2))
    (hx.ap pos) v

theorem C.drive {x : δ → Tape} {s : δ → Baire}
    (hs : C o s) (hx : C o (fun a => bit (x a))) (hf : C o f) (hg : C o g) :
    C o (fun a i => Boards.drive (s a) (x a) (f a i) (g a i)) := by
  have m := (C.fill (x:=x) hx hf.right hg.right).pair (C.kon 0)
  have u := hf.left.push m
  have r := hs.ap u
  exact (u.push r).pair ((hf.right.cat m.block).cat r.block)

theorem C.state {x : δ → Tape} {s : δ → Baire}
    (hs : C o s) (hx : C o (fun a => bit (x a))) :
    C o (fun a => Boards.state (s a) (x a)) := by
  have l := C.drive (x:=x) hs hx C.id.right.right.left C.id.right.right.right
  have r := C.drive (x:=x) hs hx C.id.right.right.right l
  exact C.loop (s:=fun a _ _ u => Boards.round (s a) (x a) u)
    C.id (C.kon _) (l.pair r)

theorem C.joinLeft {x y : δ → Tape}
    (h : C o (fun a => bit (MissingMass.join (x a,y a)))) :
    C o (fun a => bit (x a)) := by
  apply (h.ap (C.id.add C.id)).congr
  intro a i
  simp only [bit,MissingMass.join,show (i+i)%2=0 by omega,ite_true,
    show (i+i)/2=i by omega]

theorem C.joinRight {x y : δ → Tape}
    (h : C o (fun a => bit (MissingMass.join (x a,y a)))) :
    C o (fun a => bit (y a)) := by
  apply (h.ap (C.id.add C.id).succ).congr
  intro a i
  simp only [bit,MissingMass.join,show (i+i+1)%2≠0 by omega,ite_false,
    show (i+i+1)/2=i by omega]

theorem xor_le_join (r t x : Tape) (he : ∀ i, Bool.xor (r i) (t i) = x i) :
    ActualTuringLe x (MissingMass.join (r,t)) := by
  have h := C.self (fun _ : ℕ => bit (MissingMass.join (r,t)))
  have u := C.joinLeft (x:=fun _ => r) (y:=fun _ => t) h
  have v := C.joinRight (x:=fun _ => r) (y:=fun _ => t) h
  apply Can.le
  exact (C.xor (x:=fun _ => r) (y:=fun _ => t) u v).congr fun a i =>
    congrArg Bool.toNat (he i)

theorem winning_cone (Z : TransitiveZF M) (I : R M → U)
    (hdown : ∀ x a b : R M, ActualTuringLe a.val b.val →
      deg M b.val ∈ I x → deg M a.val ∈ I x)
    (hjoin : ∀ x a b : R M, deg M a.val ∈ I x → deg M b.val ∈ I x →
      deg M (MissingMass.join (a.val,b.val)) ∈ I x)
    (s : Baire) (hs : seqCode s ∈ M)
    (win : ∀ p : Baire, seqCode p ∈ M → Follows s 1 p → ¬ bad M I p) :
    ∃ c : R M, ∀ x : R M, ActualTuringLe c.val x.val → deg M x.val ∈ I x := by
  refine ⟨⟨_,strategyTape_mem Z hs⟩,fun x hx => ?_⟩
  let p := finished (L s x.val)
  let q := finished (Rb s x.val)
  have h := C.state (x:=fun _ : ℕ => x.val) (s:=fun _ => s)
    (can_respond (s:=s) (x:=x.val) hx) (C.self _)
  have cp : Can (bit x.val) p := h.left.left.run
  have cq : Can (bit x.val) q := h.right.left.run
  have hm := seq_bit Z x.property
  have getIdeal (t : Baire) (ht : Can (bit x.val) t) (hf : Follows s 1 t) :
      deg M (input t) ∈ I x := by
    by_contra e
    exact win t (ht.mem Z hm) hf ⟨x,ht.witness.recIn 0,e⟩
  let a : R M := ⟨input p,Can.real (x:=input p) cp.input Z hm⟩
  let b : R M := ⟨input q,Can.real (x:=input q) cq.input Z hm⟩
  have hp : deg M a.val ∈ I x := getIdeal p cp (left_spec _ _).1
  have hq : deg M b.val ∈ I x := getIdeal q cq (right_spec _ _).1
  have join_le : ActualTuringLe (MissingMass.join (a.val,b.val)) x.val :=
    EventualIdealMembership.actual_turing_join (cp.input.recIn 0) (cq.input.recIn 0)
  let u : R M := ⟨_,Can.real (x:=MissingMass.join (a.val,b.val)) (can_of_le join_le) Z hm⟩
  exact hdown x x u (xor_le_join a.val b.val x.val (xor_exact s x.val)) (hjoin x a b hp hq)
end IU823
