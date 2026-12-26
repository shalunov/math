import IU823Relations
import IUPrintedDegreeLaws855Fused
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


def leaf (p : Tape) (r : U) :=
    r = rel (fun _ j => 0 = j) ∨
    r = rel (fun i j => i+1 = j) ∨
    r = rel (fun i j => i.unpair.1 = j) ∨
    r = rel (fun i j => i.unpair.2 = j) ∨
    r = rel (fun i j => bit p i = j)

def node (f g r : U) :=
    r = rel (stepPair f g) ∨ r = rel (stepComp f g) ∨
    r = rel (stepPrim f g) ∨ r = rel (stepMu f)

def rule (p : Tape) (s r : U) :=
  r ∈ s ∨ leaf p r ∨ ∃ f : Bank M, ∃ g : Bank M,
    f.val ∈ s ∧ g.val ∈ s ∧ node f.val g.val r

variable {p : α → Tape} {r f g s : α → U}
theorem D.leaf (hp : V A (fun x => IU1082.real (p x))) (hr : V A r) :
    D A (fun x => IU823.leaf (p x) (r x)) := by
  have i := (Num.last A).up (N Z)
  have j := Num.last (A.prod (N Z))
  have o := ((hp.up _).up _).bit i
  unfold IU823.leaf
  repeat' first | apply D.or | apply V.eq hr | apply V.rel
  · exact (Num.const 0).eq j
  · exact i.succ.eq j
  · exact i.left.eq j
  · exact i.right.eq j
  · exact o.eq j

theorem D.node (hf : V A f) (hg : V A g) (hr : V A r) :
    D A (fun x => IU823.node (f x) (g x) (r x)) := by
  have i := (Num.last A).up (N Z)
  have j := Num.last (A.prod (N Z))
  have u := (hf.up (N Z)).up (N Z)
  have v := (hg.up (N Z)).up (N Z)
  unfold IU823.node
  repeat' first | apply D.or | apply V.eq hr | apply V.rel
  · exact D.stepPair u v i j
  · exact D.stepComp u v i j
  · exact D.stepPrim u v i j
  · exact D.stepMu u i j

theorem D.rule (hp : V A (fun x => IU1082.real (p x))) (hs : V A s) (hr : V A r) :
    D A (fun x => IU823.rule (M:=M) (p x) (s x) (r x)) := by
  unfold IU823.rule
  apply D.or (hr.mem hs)
  apply D.or (D.leaf hp hr)
  apply D.ex (bank Z)
  apply D.ex (bank Z)
  have u := (V.snd A (bank Z)).up (bank Z)
  have v := V.snd (A.prod (bank Z)) (bank Z)
  have h := (hs.up (bank Z)).up (bank Z)
  exact (u.mem h).and ((v.mem h).and (D.node u v ((hr.up _).up _)))

abbrev Layers (Z : TransitiveZF M) := Sub M (bank Z).set
def layer0 (Z : TransitiveZF M) : Layers Z := ⟨∅,Z.empty,fun _ h => (ZFSet.notMem_empty _ h).elim⟩

theorem next_exists (Z : TransitiveZF M) (p : RealM M) (s : Layers Z) :
    ∃ u : Layers Z, ∀ t, t ∈ u.val ↔ t ∈ (bank Z).set ∧ rule (M:=M) p.val s.val t := by
  have h := D.rule (A:=bank Z) (p:=fun _ => p.val) (V.const p.property)
    (V.const s.property.1) (V.self (bank Z))
  obtain ⟨b,hb,e⟩ := h.set
  have sub : b ⊆ (bank Z).set := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := (e _).mp ht
    exact ((bank Z).spec _).mpr ⟨x,rfl⟩
  refine ⟨⟨b,hb,sub⟩,fun t => (e t).trans ?_⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨((bank Z).spec _).mpr ⟨x,rfl⟩,hx⟩
  · rintro ⟨ht,hx⟩
    obtain ⟨x,rfl⟩ := ((bank Z).spec _).mp ht
    exact ⟨x,hx,rfl⟩

def nextLayer (Z : TransitiveZF M) (p : RealM M) (s : Layers Z) :=
  (next_exists Z p s).choose

theorem V.nextLayer {p : α → RealM M} {s : α → Layers Z}
    (hp : V A (fun x => IU1082.real (p x).val)) (hs : V A (fun x => (s x).val)) :
    V A (fun x => (IU823.nextLayer Z (p x) (s x)).val) := by
  apply V.subset (bank Z) (fun x => (IU823.nextLayer Z (p x) (s x)).property.2)
  apply (D.rule (p:=fun x => (p x.1).val) (hp.up _) (hs.up _) (V.snd A (bank Z))).congr
  intro x
  exact ((and_iff_right (((bank Z).spec _).mpr ⟨x.2,rfl⟩)).symm.trans
    ((next_exists Z (p x.1) (s x.1)).choose_spec _).symm)

def stage (Z : TransitiveZF M) (p : RealM M) (k : ℕ) : Layers Z :=
  Nat.rec (motive:=fun _ => Layers Z) (layer0 Z) (fun _ t => nextLayer Z p t) k

theorem V.stage {p : α → RealM M}
    (hp : V A (fun x => IU1082.real (p x).val)) (hn : Num A n) :
    V A (fun x => (IU823.stage Z (p x) (n x)).val) := by
  apply V.iter (b:=fun _ => layer0 Z) (s:=fun x _ t => IU823.nextLayer Z (p x) t)
    (bank Z).sub (fun _ _ h => Subtype.ext h) hn (V.const Z.empty)
  exact V.nextLayer (A:=(A.prod (N Z)).prod (bank Z).sub) (p:=fun x => p x.1.1) (s:=fun x => x.2)
    ((hp.up _).up _) (V.snd _ _)

def out (p : Tape) (c : Expr) := rel (Evaluates (bit p) c)
theorem branch_out (p : Tape) (c d : Expr) (x n z : ℕ) :
    Branch (out p c) (out p d) x n z ↔ Evaluates (bit p) (.prim c d) (Nat.pair x n) z := by
  induction n generalizing z with
  | zero => rw [Branch,evaluates_prim_zero]; exact at_rel
  | succ n ih =>
    rw [Branch,evaluates_prim_succ]
    exact exists_congr fun _ => and_congr (ih _) at_rel

theorem rel_congr {F G : ℕ → ℕ → Prop} (h : ∀ x y, F x y ↔ G x y) :
    rel F = rel G := by
  rw [show F = G from funext fun i => funext fun j => propext (h i j)]

theorem out_zero (p : Tape) : out p .zero = rel (fun _ j => 0 = j) :=
  rel_congr (evaluates_zero_exact _)
theorem out_succ (p : Tape) : out p .succ = rel (fun i j => i+1 = j) :=
  rel_congr (evaluates_succ_exact _)
theorem out_left (p : Tape) : out p .left = rel (fun i j => i.unpair.1 = j) :=
  rel_congr (evaluates_left_exact _)
theorem out_right (p : Tape) : out p .right = rel (fun i j => i.unpair.2 = j) :=
  rel_congr (evaluates_right_exact _)
theorem out_oracle (p : Tape) : out p .oracle = rel (fun i j => bit p i = j) :=
  rel_congr (evaluates_oracle_exact _)

theorem out_pair (p : Tape) (c d : Expr) :
    out p (.pair c d) = rel (stepPair (out p c) (out p d)) := by
  apply rel_congr
  intro i j
  simp only [evaluates_pair_iff,stepPair,out,at_rel]
theorem out_comp (p : Tape) (c d : Expr) :
    out p (.comp c d) = rel (stepComp (out p c) (out p d)) := by
  apply rel_congr
  intro i j
  simp only [evaluates_comp,stepComp,out,at_rel]
theorem out_prim (p : Tape) (c d : Expr) :
    out p (.prim c d) = rel (stepPrim (out p c) (out p d)) := by
  apply rel_congr
  intro i j
  unfold stepPrim
  rw [branch_out,Nat.pair_unpair]
theorem out_mu (p : Tape) (c : Expr) :
    out p (.mu c) = rel (stepMu (out p c)) := by
  apply rel_congr
  intro i j
  simp only [evaluates_mu,stepMu,out,at_rel]
end IU823
