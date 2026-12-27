import Internal824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824
universe u
namespace Rank
variable (M : Sets.{u})

def wf (X E : M.obj) : Prop :=
  ∀ S, M.sub S X → S ≠ M.empty → ∃ x, M.mem x S ∧ ∀ y, M.mem y S → ¬ M.atPair E x y

def child (X E x y : M.obj) : Prop := M.mem y X ∧ M.atPair E x y
def sum (X E g x t : M.obj) : Prop :=
  ∃ y s, child M X E x y ∧ M.atPair g y s ∧ (t = s ∨ M.mem t s)

def closed (X E g : M.obj) : Prop :=
  ∀ x r, M.atPair g x r →
    (∀ y, child M X E x y → ∃ s, M.atPair g y s) ∧ (∀ t, M.mem t r ↔ sum M X E g x t)

def value (X E x r : M.obj) : Prop :=
  ∃ g, closed M X E g ∧ M.atPair g x r

def calculated (X E x : M.obj) : Prop := ∃ r, value M X E x r
def coherent (X E x : M.obj) : Prop := ∀ r s, value M X E x r → value M X E x s → r = s

namespace F
open Syntax Formula
def ch (X E x y : Nat) := both (.mem y X) (cell E x y)
def sm (X E g x t : Nat) :=
  someQ (someQ (both (ch (X+2) (E+2) (x+2) 1)
    (both (cell (g+2) 1 0) (either (.eq (t+2) 0) (.mem (t+2) 0)))))
def cl (X E g : Nat) : Formula :=
  .all (.all (.imp (cell (g+2) 1 0) (both
    (.all (.imp (ch (X+3) (E+3) 2 0) (someQ (cell (g+4) 1 0))))
    (.all (equiv (.mem 0 1) (sm (X+3) (E+3) (g+3) 2 0))))))
def val (X E x r : Nat) :=
  someQ (both (cl (X+1) (E+1) 0) (cell 0 (x+1) (r+1)))
def calcd (X E x : Nat) := someQ (val (X+1) (E+1) (x+1) 0)
def coh (X E x : Nat) : Formula :=
  .all (.all (.imp (val (X+2) (E+2) (x+2) 1) (.imp (val (X+2) (E+2) (x+2) 0) (.eq 1 0))))

variable {M} (h : ZF M) (v : Nat → M.obj)
include h
theorem ch_ok (X E x y : Nat) :
    (ch X E x y).holds M.mem v ↔ child M (v X) (v E) (v x) (v y) := by
  simp only [ch, both_ok, mem_ok, cell_ok _ h, child]
theorem sm_ok (X E g x t : Nat) :
    (sm X E g x t).holds M.mem v ↔ sum M (v X) (v E) (v g) (v x) (v t) := by
  simp only [sm, some_ok, both_ok, ch_ok h, cell_ok _ h, either_ok, eq_ok, mem_ok, push, sum]
theorem cl_ok (X E g : Nat) :
    (cl X E g).holds M.mem v ↔ closed M (v X) (v E) (v g) := by
  simp only [cl, all_ok, imp_ok, cell_ok _ h, both_ok, ch_ok h, some_ok, equiv_ok,
    mem_ok, sm_ok h, push, closed]
theorem val_ok (X E x r : Nat) :
    (val X E x r).holds M.mem v ↔ value M (v X) (v E) (v x) (v r) := by
  simp only [val, some_ok, both_ok, cl_ok h, cell_ok _ h, push, value]
theorem calc_ok (X E x : Nat) :
    (calcd X E x).holds M.mem v ↔ calculated M (v X) (v E) (v x) := by
  simp only [calcd, some_ok, val_ok h, push, calculated]
theorem coh_ok (X E x : Nat) :
    (coh X E x).holds M.mem v ↔ coherent M (v X) (v E) (v x) := by
  simp only [coh, all_ok, imp_ok, val_ok h, eq_ok, push, coherent]
end F

variable {M} (h : ZF M) {X E : M.obj} (w : wf M X E)
include h w

theorem induction (P : M.obj → Prop) (q : Formula) (s : Nat → M.obj)
    (repr : ∀ x, q.holds M.mem (push x s) ↔ P x)
    (step : ∀ x, M.mem x X → (∀ y, child M X E x y → P y) → P x) :
    ∀ x, M.mem x X → P x := by
  obtain ⟨S,hS⟩ := h.separation (Syntax.neg q) s X
  have H : ∀ x, M.mem x S ↔ M.mem x X ∧ ¬P x := by
    intro x
    rw [hS, Syntax.neg_ok, repr]
  intro x hx
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,ha,least⟩ := w S (fun _ hy => ((H _).mp hy).1) (h.ne_empty ((H _).mpr ⟨hx,bad⟩))
  obtain ⟨ha',na⟩ := (H _).mp ha
  apply na
  apply step a ha'
  intro b hb
  exact Classical.byContradiction fun nb => least b ((H _).mpr ⟨hb.1,nb⟩) hb.2

theorem unique : ∀ x, M.mem x X → coherent M X E x := by
  refine induction h w (coherent M X E) (F.coh 1 2 0) (push X (fun _ => E)) ?_ ?_
  · intro x
    exact F.coh_ok h _ _ _ _
  intro x _ ih
  have sub : ∀ a b, value M X E x a → value M X E x b → M.sub a b := by
    rintro a b ⟨g,hg,ag⟩ ⟨f,hf,bf⟩ t ht
    obtain ⟨y,s,hy,ys,ts⟩ := (hg _ _ ag).2 t |>.mp ht
    obtain ⟨r,yr⟩ := (hf _ _ bf).1 y hy
    have eq := ih y hy s r ⟨g,hg,ys⟩ ⟨f,hf,yr⟩
    subst r
    exact ((hf _ _ bf).2 t).mpr ⟨y,s,hy,yr,ts⟩
  intro a b ha hb
  exact h.ext _ _ fun t => ⟨sub _ _ ha hb t,sub _ _ hb ha t⟩

def canonical (M : Sets.{u}) (X E g : M.obj) : Prop :=
  ∀ x r, M.atPair g x r ↔ M.mem x X ∧ value M X E x r

theorem collect : ∃ g, canonical M X E g := by
  open F Syntax in
    obtain ⟨D,hd⟩ := h.separation (calcd 1 2 0) (push X (fun _ => E)) X
    have d : ∀ x, M.mem x D ↔ M.mem x X ∧ calculated M X E x := by
      intro x
      rw [hd, calc_ok h]
      rfl
    let p := someQ (both (val 3 4 2 0) (ord 1 2 0))
    let s := push X (fun _ => E)
    have ps : ∀ x z, p.holds M.mem (push z (push x s)) ↔
        ∃ r, value M X E x r ∧ z = M.ordered x r := by
      intro x z
      simp only [p,s,some_ok,both_ok,val_ok h,ord_ok _ h,push]
    have single : ∀ x, M.mem x D → ∃ z, p.holds M.mem (push z (push x s)) ∧
        ∀ u, p.holds M.mem (push u (push x s)) → u = z := by
      intro x hx
      obtain ⟨hx',r,hr⟩ := (d x).mp hx
      refine ⟨_,(ps x _).mpr ⟨r,hr,rfl⟩,?_⟩
      intro u hu
      obtain ⟨t,ht,rfl⟩ := (ps x u).mp hu
      rw [unique h w x hx' t r ht hr]
    obtain ⟨g,hg⟩ := h.replacement p s D single
    refine ⟨g, fun x r => ?_⟩
    constructor
    · intro hr
      obtain ⟨a,ha,eq⟩ := (hg _).mp hr
      obtain ⟨b,hb,e⟩ := (ps a _).mp eq
      obtain ⟨rfl,rfl⟩ := h.ordered_inj e
      exact ⟨((d _).mp ha).1,hb⟩
    · rintro ⟨hx,hr⟩
      exact (hg _).mpr ⟨x,(d x).mpr ⟨hx,r,hr⟩,(ps x _).mpr ⟨r,hr,rfl⟩⟩

theorem full_closed {g : M.obj} (hg : canonical M X E g) : closed M X E g := by
  intro a r ar
  obtain ⟨_,f,hf,af⟩ := (hg a r).mp ar
  have comp : ∀ b, child M X E a b → ∀ s, M.atPair f b s ↔ M.atPair g b s := by
    intro b hb s
    constructor
    · exact fun fs => (hg _ _).mpr ⟨hb.1,f,hf,fs⟩
    · intro gs
      obtain ⟨t,ft⟩ := (hf _ _ af).1 b hb
      have eq := unique h w b hb.1 t s ⟨f,hf,ft⟩ ((hg _ _).mp gs).2
      exact eq ▸ ft
  constructor
  · intro b hb
    obtain ⟨s,fs⟩ := (hf _ _ af).1 b hb
    exact ⟨s,(comp b hb _).mp fs⟩
  · intro t
    rw [(hf _ _ af).2 t]
    constructor
    · rintro ⟨b,s,hb,fs,ts⟩
      exact ⟨b,s,hb,(comp b hb s).mp fs,ts⟩
    · rintro ⟨b,s,hb,gs,ts⟩
      exact ⟨b,s,hb,(comp b hb s).mpr gs,ts⟩

omit w in
theorem sum_exists (X E g a : M.obj) : ∃ r, ∀ t, M.mem t r ↔ sum M X E g a t := by
  let D := M.sUnion (M.sUnion g)
  let U := M.sUnion (M.pair D (M.sUnion D))
  obtain ⟨r,hr⟩ := h.separation (F.sm 1 2 3 4 0) (push X (push E (push g fun _ => a))) U
  refine ⟨r, fun t => ?_⟩
  rw [hr,F.sm_ok h]
  change M.mem t U ∧ sum M X E g a t ↔ _
  refine ⟨And.right, fun ts => ⟨?_,ts⟩⟩
  obtain ⟨b,s,_,bs,e⟩ := ts
  have hs : M.mem s D := h.bound bs
  rcases e with e | e
  · exact (h.union_spec ..).mpr ⟨D,(h.pair_spec ..).mpr (.inl rfl),e.symm ▸ hs⟩
  · exact (h.union_spec ..).mpr ⟨M.sUnion D,(h.pair_spec ..).mpr (.inr rfl),
      (h.union_spec ..).mpr ⟨s,hs,e⟩⟩

omit w in
theorem adj (g a r : M.obj) :
    ∃ G, ∀ x s, M.atPair G x s ↔ M.atPair g x s ∨ x = a ∧ s = r := by
  refine ⟨M.sUnion (M.pair g (M.singleton (M.ordered a r))), fun x s => ?_⟩
  constructor
  · intro e
    obtain ⟨f,hf,he⟩ := (h.union_spec ..).mp e
    rcases (h.pair_spec ..).mp hf with eq | eq
    · exact .inl (eq ▸ he)
    · rw [eq] at he
      exact .inr (h.ordered_inj (((h.pair_spec ..).mp he).elim id id))
  · rintro (t | ⟨rfl,rfl⟩)
    · exact (h.union_spec ..).mpr ⟨g,(h.pair_spec ..).mpr (.inl rfl),t⟩
    · exact (h.union_spec ..).mpr ⟨_,(h.pair_spec ..).mpr (.inr rfl),(h.pair_spec ..).mpr (.inl rfl)⟩

theorem total : ∀ a, M.mem a X → calculated M X E a := by
  obtain ⟨g,hg⟩ := collect h w
  have cg := full_closed h w hg
  refine induction h w (calculated M X E) (F.calcd 1 2 0) (push X (fun _ => E))
    (fun _ => F.calc_ok h _ _ _ _) ?_
  intro a ha ih
  apply Classical.byContradiction
  intro na
  have n : ∀ s, ¬ M.atPair g a s := fun s e => na ⟨s, ((hg _ _).mp e).2⟩
  obtain ⟨r,hr⟩ := sum_exists h X E g a
  obtain ⟨G,hG⟩ := adj h g a r
  refine na ⟨r,G,?_,(hG _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro x s hx
  have old : (∀ y, child M X E x y → ∃ t, M.atPair g y t) ∧
      (∀ t, M.mem t s ↔ sum M X E g x t) := by
    rcases (hG _ _).mp hx with old | ⟨rfl,rfl⟩
    · exact cg _ _ old
    · refine ⟨?_,hr⟩
      intro y hy
      obtain ⟨t,ht⟩ := ih y hy
      exact ⟨t,(hg _ _).mpr ⟨hy.1,ht⟩⟩
  constructor
  · intro y hy
    obtain ⟨t,ht⟩ := old.1 y hy
    exact ⟨t,(hG _ _).mpr (.inl ht)⟩
  · intro t
    rw [old.2 t]
    constructor
    · rintro ⟨y,u,hy,hu,e⟩
      exact ⟨y,u,hy,(hG _ _).mpr (.inl hu),e⟩
    · rintro ⟨y,u,hy,hu,e⟩
      refine ⟨y,u,hy,?_,e⟩
      rcases (hG _ _).mp hu with h₁ | ⟨eq,_⟩
      · exact h₁
      · obtain ⟨v,hv⟩ := old.1 y hy
        exact False.elim (n v (eq ▸ hv))

/-- Internal replacement constructs one graph on all nodes. Its value at
a node is the union of the successors of the values of its children. -/
theorem ranks_exist :
    ∃ g, closed M X E g ∧ (∀ a, M.mem a X → ∃ r, M.atPair g a r) ∧
      ∀ x a b, M.atPair g x a → M.atPair g x b → a = b := by
  obtain ⟨g,hg⟩ := collect h w
  refine ⟨g,full_closed h w hg,?_,?_⟩
  · intro a ha
    obtain ⟨r,hr⟩ := total h w a ha
    exact ⟨r,(hg _ _).mpr ⟨ha,hr⟩⟩
  · intro x a b h₁ h₂
    obtain ⟨hx,ha⟩ := (hg x a).mp h₁
    exact unique h w x hx a b ha ((hg x b).mp h₂).2
end Rank
end Brief824
