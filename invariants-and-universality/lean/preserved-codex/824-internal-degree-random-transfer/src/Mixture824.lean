import Quantifiers824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Principal
variable {F G : Family M} {L R : Lists M} {c : Context M}

def firstHalf (h : ZF M) (i : O M) := ∃ j, i = pair h (zero h) j
def mixed (L R : Lists M) : Wire M := fun i k =>
  liftEdge h (zero h) (zero h) L.out i k ∨
    (¬ firstHalf h i ∧ ∃ j, k = pair h (one h) j ∧ compose M (snd h) R.out i j)

theorem first_half (a i : O M) : firstHalf h (pair h a i) ↔ a = zero h := by
  simp [firstHalf,pair_eq]

theorem choose_out (s : stored L) (t : stored R) : RelIn M (mixed h L R) := by
  have test : RelIn M (fun i _ => ¬ firstHalf h i) := by
    refine rel_by h _ (neg (someQ (Syntax.index 4 5 0 2))) (push M.omega fun _ => M.empty) ?_
    intro i _ _
    rw [neg_ok,some_ok]
    apply not_congr
    constructor
    · rintro ⟨a,e⟩
      rw [index_ok h _ _ _ _ _ rfl] at e
      exact ⟨⟨a,e.2.1⟩,Subtype.ext (Address.index_unique h e (Indexed.index h (zero h) ⟨a,e.2.1⟩))⟩
    · exact fun ⟨j,e⟩ => ⟨_,(index_ok h _ _ _ _ _ rfl).mpr
        (show idx M M.empty j.val i.val by rw [e]; exact Indexed.index h (zero h) j)⟩
  exact Indexed.union h (tagged h _ _ s.2.2.2.2)
    (both_rel h test (Indexed.flip h (tag h _ (Indexed.flip h
      (compose_in h (snd_in h) t.2.2.2.2)))))

theorem mix_zero (L R : Lists M) (i k : O M) :
    mixed h L R (pair h (zero h) i) k ↔ ∃ j, k = pair h (zero h) j ∧ L.out i j := by
  simp [mixed,liftEdge,first_half,pair_eq]

theorem mix_other {a : O M} (e : a ≠ zero h) (L R : Lists M) (i k : O M) :
    mixed h L R (pair h a i) k ↔ ∃ j, k = pair h (one h) j ∧ R.out i j := by
  simp [mixed,liftEdge,first_half,pair_eq,e,compose,snd_eq]

theorem mix_func (v : valid L) (w : valid R) : functional (mixed h L R) := by
  intro x
  obtain ⟨a,i,rfl⟩ := decompose h x
  by_cases d : a = zero h
  · subst a
    obtain ⟨j,e,b⟩ := v.2 i
    refine ⟨_,(mix_zero h ..).mpr ⟨j,rfl,e⟩,?_⟩
    intro k q
    obtain ⟨t,rfl,l⟩ := (mix_zero h ..).mp q
    rw [b t l]
  · obtain ⟨j,e,b⟩ := w.2 i
    refine ⟨_,(mix_other h d ..).mpr ⟨j,rfl,e⟩,?_⟩
    intro k q
    obtain ⟨t,rfl,l⟩ := (mix_other h d ..).mp q
    rw [b t l]

def mix (L R : Lists M) : Lists M := {Game.combine h L R with out := mixed h L R}

theorem mix_parts {U : c.B.obj} (z : reads (mix h L R) c U) :
    (∃ S, reads L c S ∧ ∀ i, output (mix h L R) (valAt c U) (pair h (zero h) i) ↔
      output L (valAt c S) i) ∧
    (∃ T, reads R c T ∧ ∀ i, output (mix h L R) (valAt c U) (pair h (one h) i) ↔
      output R (valAt c T) i) := by
  have ne := (numbers h).1
  obtain ⟨S,s,b⟩ := partition h c U (zero h)
  obtain ⟨T,t,d⟩ := partition h c U (one h)
  refine ⟨⟨S,⟨s,?_⟩,?_⟩,⟨T,⟨t,?_⟩,?_⟩⟩
  · rw [b]
    intro i
    exact (z.2 (pair h (zero h) i)).trans (by
      simp only [mix,Game.combine]
      unfold Game.rows2 Game.edges2
      simp only [any_union,any_row,any_tile,
        ne,false_and,true_and,or_false])
  · intro i
    simp only [output,mix,mix_zero,b]
    exact ⟨fun ⟨_,⟨k,rfl,m⟩,q⟩ => ⟨k,m,q⟩,fun ⟨k,m,q⟩ => ⟨_,⟨k,rfl,m⟩,q⟩⟩
  · rw [d]
    intro i
    exact (z.2 (pair h (one h) i)).trans (by
      simp only [mix,Game.combine]
      unfold Game.rows2 Game.edges2
      simp only [any_union,any_row,any_tile,
        Ne.symm ne,false_and,true_and,false_or])
  · intro i
    simp only [output,mix,mix_other h (Ne.symm ne),d]
    exact ⟨fun ⟨_,⟨k,rfl,m⟩,q⟩ => ⟨k,m,q⟩,fun ⟨k,m,q⟩ => ⟨_,⟨k,rfl,m⟩,q⟩⟩
end Brief824.Degree
