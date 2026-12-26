import IU633Regular
open IU16410 IU823FO Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {K X Y b x y : M.obj}
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

structure Rel (M : Model.{u}) where
  r : M.obj → M.obj → Prop
  defn : ∀ {Δ : Type u} {B : Ctx M Δ} {x y : Δ → M.obj}, V B x → V B y →
    D B (fun t => r (x t) (y t))
def membership (M : Model.{u}) : Rel M := ⟨M.mem,fun h k => h.mem k⟩

namespace Rel
variable (L : Rel M)
def possible (X x y : M.obj) := ∃ f, ∀ z, M.mem z X → L.r z x →
    M.mem (read M f z) y ∧
    ∀ t, M.mem t X → L.r t z → M.mem (read M f t) (read M f z)
def placed (X K x : M.obj) := ∃ y, M.mem y K ∧ L.possible X x y
def pos (X K x : M.obj) := pick M.empty fun y => M.mem y K ∧ L.possible X x y ∧
    ∀ z, M.mem z K → L.possible X x z → y = z ∨ M.mem y z
variable {f g i : Γ → M.obj}
theorem possibleDef (u : V C f) (v : V C g) (w : V C i) :
    D C (fun t => L.possible (f t) (g t) (i t)) := by
  unfold possible
  repeat' first | with_reducible apply L.defn | fo1
theorem placedDef (u : V C f) (K : M.obj) (v : V C g) :
    D C (fun t => L.placed (f t) K (g t)) := by
  unfold placed
  repeat' first | with_reducible apply L.possibleDef | fo1
theorem posDef (u : V C f) (K : M.obj) (v : V C g) :
    V C (fun t => L.pos (f t) K (g t)) := by
  unfold pos
  apply V.pick (V.const _)
  repeat' first | with_reducible apply L.possibleDef | fo1

theorem spec (k : (model M).ordinal K) (p : L.placed X K x) :
    M.mem (L.pos X K x) K ∧ L.possible X x (L.pos X K x) ∧
    ∀ z, M.mem z K → L.possible X x z → L.pos X K x = z ∨ M.mem (L.pos X K x) z := by
  obtain ⟨y,hy,t⟩ := p
  obtain ⟨Z,hz⟩ := sep K (L.possibleDef (V.const X) (V.const x) (V.root M))
  obtain ⟨a,ha,la⟩ := k.2 Z (fun _ v => ((hz _).mp v).1)
    ⟨y,(hz _).mpr ⟨hy,t⟩⟩
  let P := fun a => M.mem a K ∧ L.possible X x a ∧
    ∀ b, M.mem b K → L.possible X x b → a = b ∨ M.mem a b
  have l := (hz _).mp ha
  have u : P a := ⟨l.1,l.2,fun b h i => la _ ((hz _).mpr ⟨h,i⟩)⟩
  have uniq (b) (hb : P b) : b = a := by
    rcases hb.2.2 a l.1 l.2 with e|v
    · exact e
    rcases u.2.2 b hb.1 hb.2.1 with e|w
    · exact e.symm
    · exact ((model M).asym _ _ v w).elim
  change P (pick M.empty P)
  rw [pick_spec u uniq]; exact u

structure Ordered (X : M.obj) : Prop where
  least : (model M).least X L.r
  trans : ∀ {a b c}, M.mem a X → M.mem b X → M.mem c X → L.r a b → L.r b c → L.r a c
  asym : ∀ a b, L.r a b → ¬ L.r b a

variable {L}
theorem descend (o : L.Ordered X) (k : (model M).ordinal K)
    (hx : M.mem x X) (hy : M.mem y X) (l : L.r x y) (p : L.placed X K y) :
    L.placed X K x ∧ M.mem (L.pos X K x) (L.pos X K y) := by
  obtain ⟨h,⟨g,hg⟩,_⟩ := L.spec k p
  have w := hg _ hx l
  have v := (k.1 _ h).1 _ w.1
  have u : L.possible X x (read M g x) :=
    ⟨g,fun a ha t => ⟨w.2 a ha t,(hg a ha (o.trans ha hx hy t l)).2⟩⟩
  have q : L.placed X K x := ⟨_,v,u⟩
  refine ⟨q,?_⟩
  rcases (L.spec k q).2.2 _ v u with e|e
  · rw [e]; exact w.1
  exact (k.1 _ h).2 _ w.1 _ e

theorem achieve (o : L.Ordered X) (k : (model M).ordinal K)
    (h : ∀ z, M.mem z X → L.r z x → L.placed X K z ∧ M.mem (L.pos X K z) y) :
    L.possible X x y := by
  let f := L.pos X K
  have v : V (base M) f := L.posDef (V.const X) K (V.root M)
  obtain ⟨g,eg,a⟩ := formFn (X:=X) (Y:=img M X f) v
    (fun _ t => (img_mem _ v _).mpr ⟨_,t,rfl⟩)
  have eq {z} (hz : M.mem z X) : read M g z = L.pos X K z :=
    eg.2.1 (read_mem (M:=M) eg hz).2 (a _ hz)
  refine ⟨g,fun z hz l => ?_⟩
  rw [eq hz]
  exact ⟨(h z hz l).2, fun t ht u => by
    rw [eq ht]; exact (descend o k ht hz u (h z hz l).1).2⟩

theorem noHole (o : L.Ordered X) (k : (model M).ordinal K)
    (hy : M.mem y K) (gap : ∀ z, M.mem z X → L.placed X K z → L.pos X K z ≠ y)
    (hx : M.mem x X) : L.placed X K x ∧ M.mem (L.pos X K x) y := by
  apply Classical.byContradiction
  intro n
  obtain ⟨Z,hz⟩ := sep X (((L.placedDef (V.const X) K (V.root M)).and
    ((L.posDef (V.const X) K (V.root M)).mem (V.const y))).neg)
  obtain ⟨a,ha,la⟩ := o.least Z (fun _ v => ((hz _).mp v).1)
    ⟨x,(hz _).mpr ⟨hx,n⟩⟩
  obtain ⟨m,w⟩ := (hz _).mp ha
  have t : L.possible X a y := by
    apply achieve o k
    intro z hz' l
    apply Classical.byContradiction
    intro bad
    rcases la z ((hz _).mpr ⟨hz',bad⟩) with rfl|s
    · exact o.asym _ _ l l
    · exact o.asym _ _ l s
  have u : L.placed X K a := ⟨y,hy,t⟩
  exact w ⟨u,((L.spec k u).2.2 _ hy t).resolve_left (gap _ m u)⟩

theorem inj (o : L.Ordered X) (k : (model M).ordinal K)
    (hx : M.mem x X) (hy : M.mem y X) (p : L.placed X K x) (q : L.placed X K y)
    (h : L.pos X K x = L.pos X K y) : x = y := by
  obtain ⟨a,ha,la⟩ := o.least (M.pair x y) (by
    intro z hz
    rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;> assumption)
    ⟨x,(M.pair_spec _ _ _).mpr (.inl rfl)⟩
  have r {z} (hz : M.mem z X) (u : L.placed X K z) (l : M.mem z (M.pair x y))
      (e : L.pos X K a = L.pos X K z) : a = z := by
    rcases la _ l with t|t
    · exact t
    have v := (descend o k (by
      rcases (M.pair_spec _ _ _).mp ha with rfl|rfl <;> assumption) hz t u).2
    rw [e] at v
    exact ((model M).asym _ _ v v).elim
  rcases (M.pair_spec _ _ _).mp ha with rfl|rfl
  · exact r hy q ((M.pair_spec _ _ _).mpr (.inr rfl)) h
  exact (r hx p ((M.pair_spec _ _ _).mpr (.inl rfl)) h.symm).symm

end Rel
end IU633FO
