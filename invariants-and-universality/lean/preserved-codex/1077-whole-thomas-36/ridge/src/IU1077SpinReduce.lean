import IU1077Spinning
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)

variable {H : Subgroup G} {Y : Set G} {a b g r u : G}

theorem moved (g : G) (hr : r ∈ P.R a) : g*r*g⁻¹ ∈ P.R (g*a) := by
  rw [P.move]
  exact ⟨r,hr,rfl⟩

theorem shift_out (hg : g ∈ H) (ha : ¬ P.R a ≤ H) : ¬ P.R (g*a) ≤ H := by
  intro le
  apply ha
  intro r hr
  have t := H.mul_mem (H.inv_mem hg) (H.mul_mem (le (P.moved g hr)) hg)
  rwa [inv_mul_cancel_right,inv_mul_cancel_left] at t

theorem shift_vis (s : Stable H Y) (hg : g ∈ H) (v : P.Visible H Y a) :
    P.Visible H Y (g*a) := by
  obtain ⟨h,u,hu,w,hw,l⟩ := v
  exact ⟨P.shift_out hg h,_,s hg hu,_,s hg hw,by rw [P.left]; exact l⟩

theorem shift_diff (g : G) (n : P.R a ≠ P.R b) : P.R (g*a) ≠ P.R (g*b) := by
  intro h
  have t := congrArg (fun K : Subgroup G => K.map (MulAut.conj g⁻¹).toMonoidHom) h
  rw [← P.move,← P.move,inv_mul_cancel_left,inv_mul_cancel_left] at t
  exact n t

inductive Reduced (H : Subgroup G) (Y : Set G) : Option G → G → Prop
  | old {u : G} : u ∈ H → Reduced H Y none u
  | step {a r : G} {i : Option G} {u : G} : P.Visible H Y a → r ∈ P.R a → r ≠ 1 →
      (∀ b, i = some b → P.R b ≠ P.R a) →
      Reduced H Y i u → Reduced H Y (some a) (r*u)

theorem old_mul (s : Stable H Y) (hg : g ∈ H) {i} (t : P.Reduced H Y i u) :
    P.Reduced H Y (i.map (g*·)) (g*u) := by
  induction t with
  | old h => exact .old (H.mul_mem hg h)
  | @step a r i u v hr n diff _ ih =>
    have ne : g*r*g⁻¹ ≠ 1 := fun e => n ((MulAut.conj g).injective (e.trans (map_one _).symm))
    rw [show g*(r*u) = g*r*g⁻¹*(g*u) by group]
    refine .step (P.shift_vis s hg v) (P.moved g hr) ne ?_ ih
    intro w hw
    cases i with
    | none => contradiction
    | some i =>
      have e : g*i = w := Option.some.inj hw
      exact e ▸ P.shift_diff g (diff i rfl)

theorem new_mul (v : P.Visible H Y a) (hr : r ∈ P.R a) {i} (t : P.Reduced H Y i u) :
    ∃ j, P.Reduced H Y j (r*u) := by
  by_cases e : r = 1
  · rw [e,one_mul]; exact ⟨_,t⟩
  by_cases d : ∀ b, i = some b → P.R b ≠ P.R a
  · exact ⟨_,.step v hr e d t⟩
  push Not at d
  obtain ⟨b,rfl,eq⟩ := d
  rw [← eq] at hr
  cases t with
  | @step _ p i u v' hp _ diff tail =>
    rw [← mul_assoc]
    by_cases h : r*p = 1
    · rw [h,one_mul]; exact ⟨_,tail⟩
    exact ⟨_,.step v' (mul_mem hr hp) h diff tail⟩

theorem reduced_word (s : Stable H Y) (h : u ∈ P.extend H Y) :
    ∃ i, P.Reduced H Y i u := by
  apply Subgroup.closure_induction_left (p := fun v _ => ∃ i, P.Reduced H Y i v)
      ⟨_,.old H.one_mem⟩ _ _ h
  · rintro g (hg|⟨a,v,r⟩) _ _ ⟨i,t⟩
    · exact ⟨_,P.old_mul s hg t⟩
    exact P.new_mul v r t
  rintro g (hg|⟨a,v,r⟩) _ _ ⟨i,t⟩
  · exact ⟨_,P.old_mul s (inv_mem hg) t⟩
  exact P.new_mul v (inv_mem r) t

end
end IU1077.Spin
