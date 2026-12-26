import DropLabels
import Mathlib.Data.Nat.Find

open Function Set Filter Topology
open scoped Classical
namespace IU355
open Key

theorem Good.add {x n p a} (h : Good x n p) (v : valid x n a) (fresh : a ∉ p) :
    Good x n (p ++ [a]) := by
  refine ⟨List.nodup_append.mpr ⟨h.nd,by simp,?_⟩,?_⟩
  · rintro b hb c hc
    obtain rfl := List.mem_singleton.mp hc
    exact fun e => fresh (e ▸ hb)
  · intro b hb
    rcases List.mem_append.mp hb with u | u
    · exact h.ok _ u
    · rwa [List.mem_singleton.mp u]

def req (n : ℕ) := Nat.unpair (Nat.unpair n).1
def due (n : ℕ) (x : X) := Test x (req n).1 (Nat.unpair n).2
def task (n : ℕ) := row (req n).1 (req n).2

def marks (n : ℕ) (x : X) : Word := [mark n (bit x n), mark n (!bit x n)]

structure Ready (n : ℕ) (x : X) (p : Word) : Prop extends Good x n p where
  covered : ∀ i < n, dot i ∈ p

structure Move (n : ℕ) (x : X) (p q : Word) : Prop where
  ready : Ready (n+1) x q
  pair : p ++ marks n x <+: q
  issued : due n x → task n ∈ q

theorem Move.ext {n x p q r} (m : Move n x p q) (e : q <+: r)
    (g : Good x (n+1) r) : Move n x p r :=
  ⟨⟨g,fun i hi => e.mem (m.ready.covered i hi)⟩,m.pair.trans e,fun h => e.mem (m.issued h)⟩

theorem Move.near {n x p q} (m : Move n x p q) : ∀ᶠ y in 𝓝 x, Move n y p q := by
  filter_upwards [m.ready.toGood.local_ok, bit_local n x, test_local (req n).1
    (Nat.unpair n).2 x] with y hg hb ht
  exact ⟨⟨hg,m.ready.covered⟩,by simpa only [marks,hb] using m.pair,
    fun h => m.issued (ht.mp h)⟩

theorem advance {n x p} (r : Ready n x p) : ∃ q, Move n x p q := by
  have g : Good x (n+1) p := by
    refine ⟨r.nd,fun a ha => ?_⟩
    have h := r.ok a ha
    cases a with
    | mark i b => exact Nat.lt_succ_of_lt h
    | _ => exact h
  have free (b) : mark n b ∉ p := fun h => (lt_irrefl n) (r.ok _ h)
  have both : Good x (n+1) (p ++ marks n x) := by
    have h := (g.add (a := mark n (bit x n)) (Nat.lt_succ_self n) (free _)).add
      (a := mark n (!bit x n)) (Nat.lt_succ_self n)
      (by cases e : bit x n <;> simp [free])
    simpa [marks] using h
  obtain ⟨q,eq,gq,shown⟩ : ∃ q, p ++ marks n x <+: q ∧ Good x (n+1) q ∧
      (due n x → task n ∈ q) := by
    by_cases h : due n x ∧ task n ∉ p ++ marks n x
    · exact ⟨_,List.prefix_append _ _,both.add (a := task n) (test_fresh h.1) h.2,by simp⟩
    · exact ⟨_,List.prefix_rfl,both,fun d => Classical.byContradiction fun e => h ⟨d,e⟩⟩
  have ex : ∃ i, dot i ∉ q := by
    by_contra! hall
    exact (infinite_range_of_injective (f := dot) (by intro i j h; exact Key.dot.inj h))
      ((List.finite_toSet q).subset (by rintro _ ⟨i,rfl⟩; exact hall i))
  let i := Nat.find ex
  have new : dot i ∉ q := Nat.find_spec ex
  have low : n ≤ i := le_of_not_gt fun hi =>
    new (eq.mem (List.mem_append_left _ (r.covered _ hi)))
  have cov (j) (hj : j < n+1) : dot j ∈ q ++ [dot i] := by
    by_cases e : j = i
    · simp [e]
    exact List.mem_append_left _ (Classical.byContradiction fun miss =>
      (Nat.find_min ex (show j < i by omega)) miss)
  exact ⟨_,⟨gq.add (a := dot i) trivial new,cov⟩,eq.trans (List.prefix_append _ _),
    fun h => List.mem_append_left _ (shown h)⟩

end IU355
