import TGSpace

/-! Triangular charts commute with the prescribed actions. Equality
of both the original and the translated high keys is an exact test
for those actions on all actual inherited prefixes. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.TraceGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
variable (T : Trees) {n t d : ℕ}

theorem chart_trim (h : t ≤ d) (x : Code (n+1) d) :
    trim h (chart T n d x) = chart T n t (trim h x) := by
  funext i
  have he : lowPrefix x (i.castLE h) = lowPrefix (trim h x) i := rfl
  have hh : badge T x (i.castLE h) = badge T (trim h x) i := by
    simp only [badge,Fin.val_castLE,he]
  change encode T x (i.castLE h) = encode T (trim h x) i
  rw [encode,encode,hh]
  rfl

theorem badge_move (x : Code (n+1) (t+1)) (i : Fin (t+1))
    {g : Branch.Vector} (hg : present T n t g) :
    badge T (act T (n+1) (t+1) g x) i = badge T x i := by
  simp only [badge,orbit_move T x i hg]

theorem chart_move (x : Code (n+1) (t+1))
    {g : Branch.Vector} (hg : present T n t g) :
    chart T n (t+1) (act T (n+1) (t+1) g x) =
      act T (n+1) (t+1) g (chart T n (t+1) x) := by
  funext i
  let u := act T (n+1) (t+1) g x
  have hp := project_group (Nat.le_of_lt_succ i.isLt) hg
  change encode T u i = encode T x i + sample T (n+1) (rho i.val g)
  apply (split (nextBound n)).injective
  apply Prod.ext
  · change lo (encode T u i) = lo (encode T x i + sample T (n+1) (rho i.val g))
    rw [low_encode,lo_shift,low_encode]
    exact lo_shift _ _ _
  · change key (encode T u i) = key (encode T x i + sample T (n+1) (rho i.val g))
    have he : key (u i) = key (x i) := key_shift _ hp
    rw [high_encode,key_shift _ hp,high_encode,he,badge_move T x i hg]

theorem chart_test (ht : t ≤ n+1) (x y : Code (n+1) (t+1)) :
    ((∀ j, key (x j) = key (y j)) ∧
      key (chart T n (t+1) x (Fin.last t)) = key (chart T n (t+1) y (Fin.last t))) ↔
    ∃ g, present T n t g ∧ y = act T (n+1) (t+1) g x := by
  constructor
  · rintro ⟨hk,he⟩
    change key (encode T x (Fin.last t)) = key (encode T y (Fin.last t)) at he
    rw [high_encode,high_encode,hk] at he
    have h := (badge_exact T x y (Fin.last t) ht).mp (add_left_cancel he)
    obtain ⟨g,hg,hp⟩ := h
    refine ⟨g,hg,?_⟩
    funext j
    change y j = x j + sample T (n+1) (rho j.val g)
    apply (split (nextBound n)).injective
    apply Prod.ext
    · change lo (y j) = lo (x j + sample T (n+1) (rho j.val g))
      rw [lo_shift]
      exact congrFun hp j
    · exact (hk j).symm.trans (key_shift (x j) (project_group (Nat.le_of_lt_succ j.isLt) hg)).symm
  · rintro ⟨g,hg,rfl⟩
    refine ⟨fun i => (key_shift (x i) (project_group (Nat.le_of_lt_succ i.isLt) hg)).symm,?_⟩
    rw [chart_move T x hg]
    exact (key_shift _ (project_group (le_refl t) hg)).symm

theorem extra_blocked {n : ℕ} (hn : 0 < n) (x : Code (n+1) 2) :
    key (chart T n 2 x (Fin.last 1)) ≠
    key (chart T n 2 (act T (n+1) 2 (extra T) x) (Fin.last 1)) := by
  intro hk
  have he (j : Fin 2) : key (x j) = key (act T (n+1) 2 (extra T) x j) := by
    change key (x j) = key (x j + sample T (n+1) (rho j.val (extra T)))
    rw [extra_fixed,key_shift _ (extra_visible T hn)]
  obtain ⟨g,hg,h⟩ := (chart_test T (n:=n) (t:=1) (by omega) _ _).mp ⟨he,hk⟩
  let j := Fin.last 1
  have hv : x j + sample T (n+1) (rho 1 (extra T)) = x j + sample T (n+1) (rho 1 g) :=
    congrFun h j
  rw [extra_fixed,rho_same hg] at hv
  have hh := congrFun (add_left_cancel hv) (⟨0,(Nat.zero_le _).trans_lt (room (n+1))⟩ : Fin (dim (n+1)))
  have hz : g (label T 0) = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    have hl := ((observed_at T n 1 _).mp (hg hmem)).1
    have h₁ : (label T 0).length = 1 := first_length T
    omega
  simp [sample,extra,hz] at hh

end ToralAbC.Nested.TraceGauge
