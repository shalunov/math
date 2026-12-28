/-
A separate checked Borel cone dichotomy. This supplies the "throughout
a cone" reading of noncomparison, in addition to the strict part of
the Martin preorder. Only Borel determinacy is used.
-/
import IU42OneJump

open IUA11.Game IUA42.IntervalGame
set_option autoImplicit false
noncomputable section
namespace IUA42

namespace BitGame

def turn (s : Strategy) (p n : ℕ) (x : Tape) (l : List ℕ) : ℕ × ℕ :=
  if p = 0 then (s l,(x n).toNat)
  else ((x n).toNat,s (l ++ [(x n).toNat]))

def pastPair (s : Strategy) (p : ℕ) (x : Tape) : ℕ → List ℕ :=
  Nat.rec [] (fun n l => l ++ [(turn s p n x l).1,(turn s p n x l).2])

def moves (s : Strategy) (p : ℕ) (x : Tape) (n : ℕ) := turn s p n x (pastPair s p x n)

def run (s : Strategy) (p : ℕ) (x : Tape) : Play :=
  roll (fun n => (moves s p x n).1) (fun n => (moves s p x n).2)

theorem history_run (s : Strategy) (p : ℕ) (x : Tape) (n : ℕ) :
    history (run s p x) n = pastPair s p x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hist_succ,ih,run,p_roll,q_roll]
    rfl

theorem follow (s : Strategy) (p : ℕ) (x : Tape) (hp : p = 0 ∨ p = 1) :
    follows p s (run s p x) := by
  rcases hp with rfl|rfl
  · apply follows_p
    intro n
    rw [history_run,run,p_roll]
    rfl
  · apply follows_q
    intro n
    rw [history_run,run,q_roll,p_roll]
    rfl

def readPlay (z : Play) := join (fun n => pMove z n == 1) (fun n => qMove z n == 1)

theorem read_meas : Measurable readPlay := by
  have hb := measurable_of_countable (fun k : ℕ => k == 1)
  have hm (n : ℕ) : Measurable (fun z : Play => z n == 1) := hb.comp (measurable_pi_apply _)
  exact measurable_join (Measurable.of_eval fun n => hm (2*n))
    (Measurable.of_eval fun n => hm (2*n+1))

theorem other_side (s : Strategy) (p : ℕ) (x : Tape) : Red x (readPlay (run s p x)) := by
  let u := fun n => pMove (run s p x) n == 1
  let v := fun n => qMove (run s p x) n == 1
  change Red x (join u v)
  by_cases h : p = 0
  · have he : v = x := by
      funext n
      simp [v,run,moves,turn,h]
    rw [he]
    exact right_red _ _
  · have he : u = x := by
      funext n
      simp [u,run,moves,turn,h]
    rw [he]
    exact left_red _ _

theorem moves_use (s : Strategy) (p n : ℕ) : FinUse fun x => moves s p x n := by
  have hu (n : ℕ) : ∀ x y, Initial n x y → pastPair s p x n = pastPair s p y n := by
    intro x y
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      have he := ih (h.mono (Nat.le_succ n))
      change pastPair s p x n ++ [(moves s p x n).1,(moves s p x n).2] =
        pastPair s p y n ++ [(moves s p y n).1,(moves s p y n).2]
      simp only [moves,turn,he,h n (by omega)]
  refine ⟨n+1,fun x y h => ?_⟩
  simp only [moves,turn,hu n x y (h.mono (Nat.le_succ n)),h n (by omega)]

theorem run_map (s : Strategy) (p : ℕ) : FinMap fun x => readPlay (run s p x) := by
  intro i
  simp only [readPlay,join,run,p_roll,q_roll]
  exact (moves_use s p i.unpair.2).post fun z =>
    bif i.unpair.1 == 0 then z.1 == 1 else z.2 == 1

end BitGame

theorem borel_cone {P : Tape → Prop} (hm : MeasurableSet {x | P x})
    (hi : ∀ ⦃x y⦄, Same x y → (P x ↔ P y)) : OnCone P ∨ OnCone fun x => ¬ P x := by
  let W := BitGame.readPlay ⁻¹' {x | P x}
  have h (p : ℕ) (hp : p = 0 ∨ p = 1) (hw : wins p W) : OnCone fun x => P x ↔ p = 0 := by
    obtain ⟨s,hs⟩ := hw
    obtain ⟨d,hd⟩ := (BitGame.run_map s p).table
    refine ⟨d,fun x hx => ?_⟩
    have he : Same x (BitGame.readPlay (BitGame.run s p x)) :=
      ⟨BitGame.other_side _ _ _,hd x hx _ (red_refl x)⟩
    exact (hi he).trans (hs _ (BitGame.follow s p x hp))
  rcases IUA11.Game.determined W (hm.preimage BitGame.read_meas) with h₀|h₁
  · exact Or.inl ((h 0 (.inl rfl) h₀).imp fun _ h' => h'.mpr rfl)
  · exact Or.inr ((h 1 (.inr rfl) h₁).imp fun _ h' hₓ => one_ne_zero (h'.mp hₓ))

theorem invariant_A : Invariant A := fun _ _ h => ⟨red_A h.1,red_A h.2⟩
theorem invariant_J : Invariant J := fun _ _ h => ⟨red_J h.1,red_J h.2⟩

theorem not_martin_iff_cofinal (F G : Tape → Tape) :
    ¬ MartinLE F G ↔ ∀ a, ∃ x, Red a x ∧ ¬ Red (F x) (G x) := by
  unfold MartinLE OnCone
  push Not
  rfl

theorem not_martin_iff_cone {F G : Tape → Tape} (hf : Measurable F) (hi : Invariant F)
    (hg : Measurable G) (hj : Invariant G) :
    ¬ MartinLE F G ↔ OnCone fun x => ¬ Red (F x) (G x) := by
  have h := borel_cone (P := fun x => Red (F x) (G x)) (measurable_red hf hg)
    (fun _ _ he => ⟨fun hr => red_trans (hi he).2 (red_trans hr (hj he).1),
      fun hr => red_trans (hi he).1 (red_trans hr (hj he).2)⟩)
  refine ⟨fun hnot => h.resolve_left hnot,?_⟩
  intro hn hp
  obtain ⟨_,h₁,h₂⟩ := (OnCone.and hn hp).nonempty
  exact h₁ h₂

theorem noncomparison {F : Tape → Tape} (hf : Measurable F) (hi : Invariant F) :
    (¬ MartinLE F A ↔ ∀ a, ∃ x, Red a x ∧ ¬ Red (F x) (A x)) ∧
    (¬ MartinLE F A ↔ ∃ a, ∀ x, Red a x → ¬ Red (F x) (A x)) :=
  ⟨not_martin_iff_cofinal F A,not_martin_iff_cone hf hi measurable_A invariant_A⟩

theorem strict_on_cone {F : Tape → Tape} (hF : Measurable F) (hi : Invariant F)
    (hf : ∀ n, MartinLE (iter n) F) (hnot : ¬ MartinLE F A) :
    OnCone fun x => Red (A x) (J (F x)) ∧ ¬ Red (J (F x)) (A x) := by
  have hn := (noncomparison hF hi).2.mp hnot
  exact OnCone.and (one_jump_le hF hi hf)
    (OnCone.imp hn fun x hx h' => hx (red_trans (le_J (F x)) h'))

theorem incomparable_case {F : Tape → Tape} (hF : Measurable F) (hi : Invariant F)
    (hnot : ¬ MartinLE F A) (hrev : ¬ MartinLE A F) :
    OnCone fun x => ¬ Red (F x) (A x) ∧ ¬ Red (A x) (F x) :=
  OnCone.and ((noncomparison hF hi).2.mp hnot)
    ((not_martin_iff_cone measurable_A invariant_A hF hi).mp hrev)

end IUA42
