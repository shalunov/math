import IU641Channels
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def AtLabel (M : Model.{u}) (f : M.obj) (k : N M) (q x : M.obj) :=
  cls3 M (arm M k 0 x) ≠ cls3 M (arm M k 1 x) ∧
    read M f (t2 M (cls3 M (arm M k 0 x)) (cls3 M (arm M k 1 x))) = q

def fiber (M : Model.{u}) (f : M.obj) (k : N M) (q : M.obj) :=
  pick M.empty fun U => ∀ x, M.mem x U ↔ M.mem x (cantor M) ∧ AtLabel M f k q x

theorem labelD (f : M.obj) {k : Γ → N M} {q x : Γ → M.obj}
    (hk : Num A k) (hq : V A q) (hx : V A x) :
    D A (fun a => AtLabel M f (k a) (q a) (x a)) := by
  unfold AtLabel t2
  repeat' first | with_reducible apply armV | with_reducible apply cls3V | fo1

theorem fiberV (f : M.obj) {k : Γ → N M} {q : Γ → M.obj} (hk : Num A k) (hq : V A q) :
    V A (fun a => fiber M f (k a) (q a)) := by
  unfold fiber
  apply V.pick (V.const _)
  repeat' first | with_reducible apply labelD | fo1

theorem fiber_spec (M : Model.{u}) (f : M.obj) (k : N M) (q x : M.obj) :
    M.mem x (fiber M f k q) ↔ M.mem x (cantor M) ∧ AtLabel M f k q x := by
  apply pick_set
  apply sep
  apply labelD <;> fo

theorem invariant_fiber (M : Model.{u}) (f : M.obj) (k : N M) (q : M.obj) :
    TailInvariant M (fiber M f k q) := by
  intro x y hx hy e
  rw [fiber_spec,fiber_spec,and_iff_right hx,and_iff_right hy,AtLabel,AtLabel,
    arm_eq e k 0,arm_eq e k 1]

theorem label_escape (ad : AD M) (f : M.obj) :
    ∃ z, M.mem z (grid M) ∧ M.mem (cls3 M z) (X3 M) ∧
      ∀ k, ¬ M.mem (fiber M f k (cls3 M z)) (largeSets M) := by
  apply escape_roster (bad:=fun k q => M.mem (fiber M f k q) (largeSets M))
  · apply V.mem _ (V.const _)
    apply fiberV <;> fo
  intro k q r _ _ a b
  obtain ⟨x,h,g⟩ := (category_base M ad).2.1 _ _ a b
  exact ((fiber_spec M _ _ _ _).mp h).2.2.symm.trans ((fiber_spec M _ _ _ _).mp g).2.2

def choices (M : Model.{u}) (f q : M.obj) (k : N M) :=
  pick M.empty fun B => ∀ r, M.mem r B ↔ Forces M r (fiber M f k q) False

theorem negativeD (f q : M.obj) {k : Γ → N M} {r : Γ → M.obj}
    (hk : Num A k) (hr : V A r) : D A (fun a => Forces M (r a) (fiber M f (k a) q) False) := by
  unfold Forces DenseCode Through
  repeat' first | with_reducible apply fiberV | with_reducible apply D.pre |
    with_reducible apply Num.look | with_reducible apply D.no | fo2

theorem choicesV (f q : M.obj) {k : Γ → N M} (hk : Num A k) :
    V A (fun a => choices M f q (k a)) := by
  unfold choices
  apply V.pick (V.const _)
  repeat' first | with_reducible apply negativeD | fo1

theorem choices_spec (M : Model.{u}) (f q : M.obj) (k : N M) (r : M.obj) :
    M.mem r (choices M f q k) ↔ Forces M r (fiber M f k q) False := by
  apply pick_set
  obtain ⟨B,e⟩ := sep (cantor M) (negativeD f q (Num.const k) (V.root M))
  exact ⟨B,fun _ => (e _).trans ⟨And.right,fun t => ⟨t.1,t⟩⟩⟩

/-- A single label and one internal sequence of actual real codes for
all shared-head charts. The partial map is tested only at distinct classes. -/
theorem binary_roster (ad : AD M) (f : M.obj) :
    ∃ z R, M.mem z (grid M) ∧ M.mem (cls3 M z) (X3 M) ∧ M.mem R (grid M) ∧
      ∀ k, Forces M (arr M R k) (fiber M f k (cls3 M z)) False := by
  obtain ⟨z,hz,hc,no⟩ := label_escape ad f
  obtain ⟨s,e⟩ := IU823FO.seq_exists M (f:=choices M f (cls3 M z))
    (choicesV _ _ (Num.norm (V.root M)))
  have nonempty (k : N M) : ∃ r : Real M, M.mem r.v (read M s k.v) := by
    rw [e]
    rcases zero_one ad (invariant_fiber M f k (cls3 M z)) with ⟨r,h⟩|⟨r,h⟩
    · exact (no k (forced_large _ h (fun _ g => ((fiber_spec _ _ _ _ _).mp g).1))).elim
    · exact ⟨⟨r,(M.power_spec _ _).mp h.1⟩,(choices_spec _ _ _ _ _).mpr h⟩
  obtain ⟨r,⟨R,g⟩,h⟩ := countable_choice_reals M ad s nonempty
  refine ⟨z,R,hz,hc,?_,?_⟩
  · apply (space_spec M _ _).mpr
    exact ⟨fun t => (g t).trans (by simp only [seq_read g]),fun n => by
      rw [seq_read g]; exact real_mem _⟩
  · intro k
    have u := h k
    rw [e,choices_spec] at u
    rw [arr,seq_read g]
    exact u

end IU641.FO
