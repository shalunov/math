import WSeparated1796

/-! The quotient has a countable separating sequence. All of its sections
commute. A pointwise prime-exponent bound passes to arbitrary mixed sections,
so the original variety theorem applies to this group itself. -/
noncomputable section
namespace FixedCardinal.SectionHost.ZeroQuot
open EastonBV EastonBV.Name IU1631 IU1632 Ascent
open InvariantsUniversality.ModelHistory
universe u
variable (V : Field.{u})

def gens : W.{u} := graph (fun i : Label.{u} => cls V (atom i))

theorem words (l : List Label.{u}) :
    ⊤ ≤ beq ((tests V).word (gens V) l) (cls V (l.map atom).prod) := by
  induction l with
  | nil => exact diag _ _
  | cons a t h =>
    rw [List.map_cons,List.prod_cons]
    exact mul_eq (graph_read (fun i : Label.{u} => cls V (atom i)) a).ge h

theorem chart : Chart (tests V) V (gens V) := by
  refine ⟨le_inf (Raw.family_graph (fun i : Label.{u} => cls V (atom i))).1.ge
    (le_iInf fun i => inside (graph_read (fun i : Label.{u} => cls V (atom i)) i).ge),?_,?_⟩
  · intro i l
    exact in_ball i (le_top.trans (words V l)) (reads_word V i l).ge
  · intro i
    obtain ⟨j,hj⟩ := smaller V i
    refine ⟨j,fun l => ?_⟩
    exact (WTests.shift (words V l)).trans ((hj (l.map atom).prod).trans_eq (reads_word V i l))

theorem commutes (x y : (group V).Section) : x * y = y * x := by
  apply WGroup.ext
  refine comp ((group V).mul_val x y) (comp ?_ (Ascent.flip ((group V).mul_val y x)))
  exact (le_inf ((group V).full x).ge ((group V).full y).ge).trans (swap V _ _)

theorem power_at {b : C.{u}} {x : (group V).Section} {a : Free.{u}}
    (h : b ≤ beq ((group V).val x) (cls V a)) (n : ℕ) :
    b ≤ beq ((group V).val (x ^ n)) (cls V (a ^ n)) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact le_top.trans (group V).one_val
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact comp (le_top.trans ((group V).mul_val _ _)) (mul_eq ih h)

theorem exponent {q : ℕ} (p : Primes q V) (x : (group V).Section) : x ^ q = 1 := by
  apply WGroup.ext
  apply pieces (V := V) (x := (group V).val x) ((group V).full x).ge
  intro a
  refine comp (power_at V inf_le_right q) (comp (encode ?_)
    (Ascent.flip (le_top.trans (group V).one_val)))
  refine le_iInf fun i => ?_
  rw [mul_one,near_inv]
  refine le_top.trans (truth_all fun z => ?_).ge
  change ‖ev V z (q • a.toAdd)‖ < _
  rw [map_nsmul]
  have e : q • ev V z a.toAdd = 0 := (p z).2.2 (Multiplicative.ofAdd (ev V z a.toAdd))
  rw [e,norm_zero]
  exact (eps _).property

theorem variety (T : Set GroupIdentity) (ht : NontrivialVariety.{u} T) :
    ∃ q : ℕ, q.Prime ∧ ∀ U : Field.{u}, Primes q U →
      SatisfiesGroupIdentities (group U).Section T := by
  obtain ⟨q,hq,h⟩ := variety_prime T ht
  exact ⟨q,hq,fun U hp => h _ (commutes U) (exponent U hp)⟩

end FixedCardinal.SectionHost.ZeroQuot
