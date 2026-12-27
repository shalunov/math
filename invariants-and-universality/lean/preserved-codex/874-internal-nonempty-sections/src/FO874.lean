import Defs874
open IU16410
set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU874
variable {M : Sets.{u}}

namespace F
open Formula
def neg (p : Formula) : Formula := .imp p .bot
def both (p q : Formula) : Formula := neg (.imp p (neg q))
def either (p q : Formula) : Formula := .imp (neg p) q
def iffF (p q : Formula) : Formula := both (.imp p q) (.imp q p)
def ex (p : Formula) : Formula := neg (.all (neg p))

variable {α : Type u} {e : α → α → Prop} {s : Nat → α}
variable {p q : Formula} {i j : Nat}
theorem eqH : holds e s (.eq i j) ↔ s i = s j := by rw [holds]
theorem memH : holds e s (.mem i j) ↔ e (s i) (s j) := by rw [holds]
theorem impH : holds e s (.imp p q) ↔ (holds e s p → holds e s q) := by rw [holds]
theorem allH : holds e s (.all p) ↔ ∀ x, holds e (push x s) p := by rw [holds]
theorem negH : holds e s (neg p) ↔ ¬ holds e s p := by
  rw [neg, impH, holds]
theorem bothH : holds e s (both p q) ↔ holds e s p ∧ holds e s q := by
  rw [both, negH, impH, negH]
  exact ⟨fun h => ⟨Classical.byContradiction fun f => h (fun t => False.elim (f t)),
    Classical.byContradiction fun f => h fun _ => f⟩, fun ⟨h,g⟩ f => f h g⟩
theorem eitherH : holds e s (either p q) ↔ holds e s p ∨ holds e s q := by
  rw [either, impH, negH]
  exact ⟨fun h => (Classical.em _).elim Or.inl (fun n => .inr (h n)),
    fun h n => h.elim (fun f => False.elim (n f)) id⟩
theorem iffH : holds e s (iffF p q) ↔ (holds e s p ↔ holds e s q) := by
  rw [iffF, bothH, impH, impH]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
theorem exH : holds e s (ex p) ↔ ∃ x, holds e (push x s) p := by
  rw [ex, negH, allH]
  exact ⟨fun h => Classical.byContradiction (fun f =>
    h fun x => negH.mpr fun g => f ⟨x,g⟩),
    fun ⟨x,h⟩ n => negH.mp (n x) h⟩

def pairF (t x y : Nat) : Formula :=
  .all (iffF (.mem 0 (t+1)) (either (.eq 0 (x+1)) (.eq 0 (y+1))))
def orderedF (t x y : Nat) : Formula :=
  ex (ex (both (pairF 1 (x+2) (x+2))
    (both (pairF 0 (x+2) (y+2)) (pairF (t+2) 1 0))))
def graphF (f x y : Nat) : Formula :=
  ex (both (.mem 0 (f+1)) (orderedF 0 (x+1) (y+1)))

variable (z : ZF M)
include z
theorem pairH (v : Nat → M.obj) (t x y : Nat) :
    holds M.mem v (pairF t x y) ↔ v t = M.pair (v x) (v y) := by
  simp only [pairF, allH, iffH, memH, eitherH, eqH, push]
  constructor
  · exact fun h => z.ext _ _ fun a => (h a).trans (z.pair_spec _ _ _).symm
  · intro h a; rw [h, z.pair_spec]
theorem orderedH (v : Nat → M.obj) (t x y : Nat) :
    holds M.mem v (orderedF t x y) ↔ v t = M.ordered (v x) (v y) := by
  simp only [orderedF, exH, bothH, pairH z, push]
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩; exact h
  · exact fun h => ⟨_, _, rfl,rfl,h⟩
theorem graphH (v : Nat → M.obj) (f x y : Nat) :
    holds M.mem v (graphF f x y) ↔ M.atPair (v f) (v x) (v y) := by
  simp only [graphF, exH, bothH, orderedH z, memH, push]
  constructor
  · rintro ⟨a,h,rfl⟩; exact h
  · exact fun h => ⟨_, h, rfl⟩
end F

namespace ZF
variable (z : ZF M) {x y a b t f A D : M.obj}
include z
theorem pairEq (h : M.pair x y = M.pair a b) : x = a ∧ y = b ∨ x = b ∧ y = a := by
  have hp (c : M.obj) : c = x ∨ c = y ↔ c = a ∨ c = b := by
    rw [← z.pair_spec, h, z.pair_spec]
  rcases (hp x).mp (.inl rfl) with rfl|rfl <;>
    rcases (hp y).mp (.inr rfl) with rfl|rfl
  · have hh := (hp b).mpr (.inr rfl)
    have e := hh.elim id id; subst b; exact .inl ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩
  · have hh := (hp a).mpr (.inl rfl)
    have e := hh.elim id id; subst a; exact .inl ⟨rfl,rfl⟩

theorem orderedEq (h : M.ordered x y = M.ordered a b) : x = a ∧ y = b := by
  rcases z.pairEq h with ⟨p,q⟩|⟨p,q⟩
  · have e : x = a := (z.pairEq p).elim And.left And.left
    subst a
    rcases z.pairEq q with t|⟨rfl,rfl⟩
    · exact ⟨rfl,t.2⟩
    · exact ⟨rfl,rfl⟩
  · rcases z.pairEq p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals exact ⟨rfl,(z.pairEq q).elim And.right And.right⟩

theorem app_eq (hf : M.Map f A D) (h : M.atPair f x y) : M.app f x = y := by
  obtain ⟨t,_,e⟩ := hf.1 _ h
  obtain ⟨rfl,h'⟩ := z.orderedEq e
  exact h'.symm
theorem graph_iff (hf : M.Map f A D) (hx : M.mem x A) :
    M.atPair f x y ↔ M.app f x = y := by
  refine ⟨z.app_eq hf, ?_⟩
  rintro rfl
  exact (hf.2 x hx).2
theorem mapext {g E : M.obj} (hf : M.Map f A D) (hg : M.Map g A E)
    (h : ∀ i, M.mem i A → M.app f i = M.app g i) : f = g := by
  apply z.ext
  intro c
  constructor
  · intro hc
    obtain ⟨i,hi,rfl⟩ := hf.1 _ hc
    rw [h _ hi]
    exact (hg.2 i hi).2
  · intro hc
    obtain ⟨i,hi,rfl⟩ := hg.1 _ hc
    rw [← h _ hi]
    exact (hf.2 i hi).2
end ZF
end IU874
