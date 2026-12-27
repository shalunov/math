import D8111Moves

/-! A strategy for the same real payoff code transfers along a
transitive common-omega inclusion, even against new counterplays. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {I : Model.{u}}
namespace Inclusion
variable (E : Inclusion I M)

def lift (s : Fn I) := val M (E.map (graphOf s))
theorem lift_in (s : Fn I) : Inside (E.lift s) := fnVal M _
theorem lift_eq {s : Fn I} (u : Inside s) (n : N I) :
    E.num (s n) = E.lift s (E.num n) := by
  have e := E.val_eq (graphOf s) n
  rwa [u.graph.fun_eq] at e

theorem history_eq (a b n : N I) :
    E.num (history (look a) (look b) n) =
    history (look (E.num a)) (look (E.num b)) (E.num n) := by
  have e := E.iter_eq 0 n
    (s:=fun i x => cp x (cp (look a i) (look b i)))
    (t:=fun i x => cp x (cp (look (E.num a) i) (look (E.num b) i)))
    ((lookup_in a).hh (lookup_in b)) (fun i j => by rw [E.cp_eq,E.cp_eq,E.look_eq,E.look_eq])
  rw [E.zero] at e; exact e
theorem move_eq (side : Prop) {s : Fn I} (u : Inside s) (a b n : N I) :
    moveOK side (E.lift s) (look (E.num a)) (look (E.num b)) (E.num n) ↔
      moveOK side s (look a) (look b) n := by
  simp only [moveOK,← E.history_eq,← E.cp_eq,← E.look_eq,← E.lift_eq u,E.eqN]

theorem mismatch_eq (side : Prop) {s : Fn I} (u : Inside s) (i : N I) :
    E.num (mismatch side s i) = mismatch side (E.lift s) (E.num i) := by
  simp only [mismatch,← E.lo_eq,← E.hi_eq,E.move_eq side u,apply_ite E.num,
    E.zero,E.cp_eq,E.succ]
theorem violations_eq (side : Prop) {s : Fn I} (u : Inside s) (i : N I) :
    E.num (violations side s i) = violations side (E.lift s) (E.num i) := by
  unfold violations
  rw [← E.lo_eq,← E.zero,E.eqN,apply_ite E.num]
  have e : E.num (first i) = first (E.num i) := by rw [first,E.look_eq,E.zero]; rfl
  simp only [unionTag,leafTag,E.cp_eq,E.succ,E.one,E.zero,E.mismatch_eq side u,e]

theorem aligned_follows (side : Prop) {s : Fn I} (u : Inside s) :
    E.Aligned (follows side s) (follows side (E.lift s)) := by
  obtain ⟨r,d⟩ := make_tag _ (violations_in side u)
  have e (w) : tag (E.real r) w = violations side (E.lift s) w := by
    obtain ⟨i,rfl⟩ := E.onto w
    rw [← E.tag_eq,d,E.violations_eq side u]
  have h : E.Aligned (fun p => ¬follows side s p) (fun p => ¬follows side (E.lift s) p) :=
    ⟨r,violation_reads side _ d,violation_reads side _ e⟩
  simpa only [not_not] using h.neg

variable {E} {W : M.obj} {U : I.obj}
theorem aligned_counter (d : E.Aligned (WinSet I U) (WinSet M W))
    (side : Prop) {s : Fn I} (u : Inside s) :
    E.Aligned (counter U side s) (counter W side (E.lift s)) := by
  unfold counter
  apply (E.aligned_follows side u).and
  by_cases h : side
  · simpa only [h,iff_true] using d.neg
  simpa only [h,iff_false,not_not] using d

theorem lift_strategy (d : E.Aligned (WinSet I U) (WinSet M W))
    (side : Prop) (h : Wins I U side) : Wins M W side := by
  obtain ⟨s,u,v⟩ := (wins_iff_empty _ _).mp h
  exact (wins_iff_empty _ _).mpr ⟨E.lift s,E.lift_in s,(aligned_counter d side u).empty_iff.mp v⟩
end Inclusion
end IU8111DC
