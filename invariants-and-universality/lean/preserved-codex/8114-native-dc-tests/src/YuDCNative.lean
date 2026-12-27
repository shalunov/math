import YuUniversal

/-! The universal test, its positive set of survivors, and the first
successful tail in one theorem on one relative oracle. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

theorem survivor {U : Real M} {k d : N M} (l : k < pow d) (h : Cap U d k) :
    ∃ r, ¬OpenAt U 0 r := by
  apply Classical.byContradiction
  intro e
  let V : Real M := ⟨M.omega,fun _ p => p⟩
  have q : Cap V d k := cap_mono (fun r _ => not_not.mp fun a => e ⟨r,a⟩) h
  have a : pow 0 ≤ charge V 0 0 := by
    apply (level_count 0).subset (hit_count V 0 0)
    rintro _ ⟨r,rfl⟩
    exact ⟨r,rfl,Cyl r 0,by rw [Cyl,lo_tab]; exact refl _,(cp 0 (Cyl r 0)).ok,own _ _⟩
  have b := ll (stretch_mono d a) (q 0)
  rw [pow,stretch_zero,stretch_zero] at b
  exact ir _ (tll l b)

theorem relative_universal_recurrence (X : Real M) :
    ∃ W : Real M, TLe W X ∧ Computes (bit X) (emitAll W) ∧ Enumerates (emitAll W) W ∧
      Budget W ∧ CE X W ∧ Admissible (jump X) W ∧ Cap W 1 1 ∧
      (∀ U, Oracle.Bank X U → ∀ w, Mark W 0 w ↔ Mark U 0 w) ∧
      (∀ (p : Fn M) (V : Real M), Computes (bit X) p → Enumerates p V → Budget V →
        ∃ k, ∀ j r, OpenAt V (plus j k) r → OpenAt W j r) ∧
      (∀ r, MartinLof X r ↔ ¬AllOpen W r) ∧
      (∃ r, ¬OpenAt W 0 r) ∧
      ∀ r, ¬OpenAt W 0 r → MartinLof X r ∧
        ∀ T, TLe T X → ∀ d k, k < pow d → Cap (Exit.treeOpen T) d k →
          (∀ n, bit T (Cyl (Exit.selected T r) n) = 1) ∧
          (∀ m, m < Exit.shift T r → ¬ Exit.Good T r m) ∧
          degree (Exit.selected T r) = degree r := by
  obtain ⟨W,t,p,s,b,q,c,n,h,g,e,z⟩ := Oracle.universal_test X
  have l : (1 : N M) < pow 1 := by
    rw [pow,show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
    exact next _
  refine ⟨W,t,p,s,b,c,⟨?_,n⟩,h,fun _ a w => (q w).trans (a w).symm,
    g,e,survivor l h,fun r u => ⟨z r u,fun T v d k y m => ?_⟩⟩
  · obtain ⟨f,w,a⟩ := c
    exact ⟨f,Computes.trans (le_jump _) w,a⟩
  obtain ⟨a,o,j⟩ := Exit.first_tail v y m (z r u)
  exact ⟨a,o,(degree_eq _ _).mpr j⟩

end IU8114
