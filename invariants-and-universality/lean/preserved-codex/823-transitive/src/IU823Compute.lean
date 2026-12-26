import IU823Degrees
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048

universe k
variable {δ : Type k} {o f g h : δ → Baire}

-- Uniform computations by a single expression with one numerical oracle.
def C (o f : δ → Baire) : Prop := ∃ e : Expr, ∀ a i, Evaluates (o a) e i (f a i)
theorem C.self (o : δ → Baire) : C o o :=
  ⟨.oracle,fun _ _ => (evaluates_oracle_exact _ _ _).mpr rfl⟩
theorem C.id : C o (fun _ i => i) :=
  ⟨lazyIdentity,fun _ _ => (evaluates_identity_exact _ _ _).mpr rfl⟩
theorem C.kon (n : ℕ) : C o (fun _ _ => n) :=
  ⟨readoutConstant n,fun _ _ => evaluates_readoutConstant _ _ _⟩
theorem C.congr (hf : C o f) (he : ∀ a i, f a i = g a i) : C o g :=
  (show f = g from funext fun a => funext (he a)) ▸ hf
theorem C.ap (hf : C o f) (hg : C o g) : C o (fun a i => f a (g a i)) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨.comp e d,fun a i => evaluates_comp.mpr ⟨_,hd a i,he a _⟩⟩

theorem C.pair (hf : C o f) (hg : C o g) :
    C o (fun a i => Nat.pair (f a i) (g a i)) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  exact ⟨.pair e d,fun a i => evaluates_pair_iff.mpr ⟨_,_,he a i,hd a i,rfl⟩⟩

theorem C.left (hf : C o f) : C o (fun a i => (f a i).unpair.1) :=
  C.ap (f:=fun _ i => i.unpair.1) ⟨.left,fun _ _ => (evaluates_left_exact _ _ _).mpr rfl⟩ hf
theorem C.right (hf : C o f) : C o (fun a i => (f a i).unpair.2) :=
  C.ap (f:=fun _ i => i.unpair.2) ⟨.right,fun _ _ => (evaluates_right_exact _ _ _).mpr rfl⟩ hf
theorem C.succ (hf : C o f) : C o (fun a i => f a i + 1) :=
  C.ap (f:=fun _ i => i+1) ⟨.succ,fun _ _ => (evaluates_succ_exact _ _ _).mpr rfl⟩ hf
theorem C.pred (hf : C o f) : C o (fun a i => (f a i).pred) := by
  obtain ⟨e,he⟩ := hf
  exact ⟨readoutPred e,fun a i => evaluates_readoutPred (he a i)⟩
theorem C.ifz (hf : C o f) (hg : C o g) (hh : C o h) :
    C o (fun a i => if f a i = 0 then g a i else h a i) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  obtain ⟨t,ht⟩ := hh
  refine ⟨lazySelect (readoutZeroTest e) d t,fun a i =>
    (evaluates_lazySelect (evaluates_readoutZeroTest (he a i))).mpr ?_⟩
  by_cases e : f a i = 0
  · simpa only [e,decide_true,ite_true] using hd a i
  · simpa only [e,decide_false,ite_false,Bool.false_eq_true] using ht a i

def loop (n b : ℕ) (s : ℕ → ℕ → ℕ) := Nat.rec (motive:=fun _ => ℕ) b s n
@[simp] theorem loop_zero (b : ℕ) (s : ℕ → ℕ → ℕ) : loop 0 b s = b := rfl
theorem loop_succ (n b : ℕ) (s : ℕ → ℕ → ℕ) :
    loop (n+1) b s = s n (loop n b s) := rfl

theorem C.loop {s : δ → ℕ → ℕ → ℕ → ℕ} (hn : C o f) (hb : C o g)
    (hs : C o (fun a i => s a i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2)) :
    C o (fun a i => IU823.loop (f a i) (g a i) (s a i)) := by
  obtain ⟨c,hc⟩ := (C.id.pair hn)
  obtain ⟨b,hb⟩ := hb
  obtain ⟨t,ht⟩ := hs
  refine ⟨.comp (.prim b t) c,fun a i => evaluates_comp.mpr ⟨_,hc a i,?_⟩⟩
  change Evaluates (o a) (.prim b t) (Nat.pair i (f a i)) (IU823.loop (f a i) (g a i) (s a i))
  induction f a i with
  | zero => exact evaluates_prim_zero.mpr (hb a i)
  | succ n ih =>
    apply evaluates_prim_succ.mpr
    refine ⟨_,ih,?_⟩
    simpa only [Nat.unpair_pair,loop_succ] using ht a (Nat.pair i (Nat.pair n (IU823.loop n (g a i) (s a i))))

theorem C.add (hf : C o f) (hg : C o g) : C o (fun a i => f a i + g a i) := by
  apply (C.loop (s:=fun _ _ _ k => k+1) hg hf C.id.right.right.succ).congr
  intro a i
  induction g a i with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem C.sub (hf : C o f) (hg : C o g) : C o (fun a i => f a i - g a i) := by
  apply (C.loop (s:=fun _ _ _ k => k.pred) hg hf C.id.right.right.pred).congr
  intro a i
  induction g a i with
  | zero => rfl
  | succ k ih => rw [loop_succ,ih,Nat.pred_eq_sub_one]; omega

theorem C.iflt (hf : C o f) (hg : C o g) {s t : δ → Baire} (hs : C o s) (ht : C o t) :
    C o (fun a i => if f a i < g a i then s a i else t a i) := by
  apply ((hg.sub hf).ifz ht hs).congr
  intro a i; split_ifs <;> omega

theorem C.bool (hf : C o f) : C o (fun a i => (decide (f a i ≠ 0)).toNat) := by
  apply (hf.ifz (C.kon 0) (C.kon 1)).congr
  intro a i
  by_cases h : f a i = 0 <;> simp [h]

theorem C.xor {x y : δ → Tape} (hx : C o (fun a => bit (x a)))
    (hy : C o (fun a => bit (y a))) :
    C o (fun a i => (Bool.xor (x a i) (y a i)).toNat) := by
  apply (hx.ifz hy (hy.ifz (C.kon 1) (C.kon 0))).congr
  intro a i; unfold bit; cases x a i <;> cases y a i <;> rfl

theorem C.recIn (hf : C o f) (a : δ) :
    TotalRecursiveIn (oracleSet (o a)) (f a) := by
  obtain ⟨c,hc⟩ := hf
  apply (recursiveIn_compile_exact _).mpr
  refine ⟨c,fun i y => ?_⟩
  rw [Part.mem_some_iff]
  exact ⟨fun h => evaluates_unique h (hc a i), fun h => h.symm ▸ hc a i⟩

theorem C.reduces {x y : δ → Tape} (hf : C (fun a => bit (x a)) (fun a => bit (y a)))
    (a : δ) : ActualTuringLe (y a) (x a) := hf.recIn a

theorem V.evalOut {p : α → Baire} (hp : V A (fun x => seqCode (p x))) (c : Expr) :
    V A (fun x => IU823.rel (Evaluates (p x) c)) := by
  have i := (Num.last A).up (N Z)
  have j := Num.last (A.prod (N Z))
  induction c with
  | zero => apply V.rel; exact ((Num.const 0).eq j).congr fun _ => (evaluates_zero_exact _ _ _).symm
  | succ => apply V.rel; exact (i.succ.eq j).congr fun _ => (evaluates_succ_exact _ _ _).symm
  | left => apply V.rel; exact (i.left.eq j).congr fun _ => (evaluates_left_exact _ _ _).symm
  | right => apply V.rel; exact (i.right.eq j).congr fun _ => (evaluates_right_exact _ _ _).symm
  | oracle =>
    apply V.rel
    exact ((((hp.up _).up _).read i).eq j).congr fun _ => (evaluates_oracle_exact _ _ _).symm
  | pair c d hc hd =>
    apply V.rel
    apply (D.stepPair ((hc.up _).up _) ((hd.up _).up _) i j).congr
    intro a; simp only [evaluates_pair_iff,stepPair,at_rel]
  | comp c d hc hd =>
    apply V.rel
    apply (D.stepComp ((hc.up _).up _) ((hd.up _).up _) i j).congr
    intro a; simp only [evaluates_comp,stepComp,at_rel]
  | prim c d hc hd =>
    apply V.rel
    apply (D.stepPrim ((hc.up _).up _) ((hd.up _).up _) i j).congr
    intro a
    have H (x n z : ℕ) :
        Branch (IU823.rel (Evaluates (p a.1.1) c)) (IU823.rel (Evaluates (p a.1.1) d)) x n z ↔
          Evaluates (p a.1.1) (.prim c d) (Nat.pair x n) z := by
      induction n generalizing z with
      | zero => rw [Branch,evaluates_prim_zero]; exact at_rel
      | succ n ih => rw [Branch,evaluates_prim_succ]; exact exists_congr fun _ => and_congr (ih _) at_rel
    simpa only [Nat.pair_unpair,stepPrim] using H a.1.2.unpair.1 a.1.2.unpair.2 a.2
  | mu c hc =>
    apply V.rel
    apply (D.stepMu ((hc.up _).up _) i j).congr
    intro a; simp only [evaluates_mu,stepMu,at_rel]

theorem V.compute {p q : α → Baire} (hp : V A (fun a => seqCode (p a)))
    (h : C p q) : V A (fun a => seqCode (q a)) := by
  obtain ⟨e,he⟩ := h
  apply V.seq
  apply Num.of_def
  have d := ((hp.evalOut e).up (N Z)).up (N Z)
  apply (d.atN ((Num.last A).up _) (Num.last _)).congr
  intro a
  refine at_rel.trans ?_
  refine ⟨fun h => evaluates_unique h (he a.1.1 a.1.2),fun h => ?_⟩
  rw [h]
  exact he _ _

theorem V.toBit {x : α → Tape} (h : V A (fun a => IU1082.real (x a))) :
    V A (fun a => seqCode (IU823.bit (x a))) :=
  V.seq (x:=fun a => IU823.bit (x a)) ((h.up _).bit (Num.last A))

theorem V.ofBit {x : α → Tape} (h : V A (fun a => seqCode (IU823.bit (x a)))) :
    V A (fun a => IU1082.real (x a)) := by
  apply V.real
  apply ((h.up _).atN (Num.last A) (Num.const 1)).congr
  intro a; rw [at_seq,IU823.bit]; cases x a.1 a.2 <;> simp

theorem compute_mem (Z : TransitiveZF M) {p q : Baire}
    (hp : seqCode p ∈ M) (h : C (fun _ : ℕ => p) (fun _ => q)) : seqCode q ∈ M :=
  ((V.const (A:=N Z) hp).compute (p:=fun _ => p) (q:=fun _ => q) h).memM 0
end IU823
