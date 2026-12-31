import CohenInternal.Quarter
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

theorem left_tail (U X : Real M) (w k : N M)
    (g : plus (stretch (times (factor100 M) (amt (stage U 0 n) (sample w) (lo w) n)) k)
        (amt universeSet (sample w) (lo w) n) ≤
      stretch (amt universeSet (sample w) (lo w) n) k)
    (b : Bound X (S (S (lo w)))) (l : lo w ≤ n) :
    pow n < stretch (amt (fun r => ¬Fault U X (S (S (lo w))) n r) (sample w) (lo w) n)
      (S (lo w)) := by
  let j := S (S (lo w))
  let F := Fault U X j n
  let P := fun r => ¬F r
  have e : amt universeSet (sample w) (lo w) n =
      plus (amt F (sample w) (lo w) n) (amt P (sample w) (lo w) n) := by
    apply size_add (blockR (faultR _ _ _ _) _ _)
      (blockR (P:=P) (fun r => (faultR _ _ _ _ r).neg) _ _)
      (blockL (faultL _ _ _ _) _ l) (fun _ h y => y.2 h.2)
    intro x
    exact ⟨fun v => (em (F x)).imp (fun a => ⟨v.1,a⟩) (fun b => ⟨v.1,b⟩),
      fun v => ⟨v.elim And.left And.left,trivial⟩⟩
  have y : 0 < amt universeSet (sample w) (lo w) n := by
    rcases zle (amt universeSet (sample w) (lo w) n) with f|f
    · have t := block_full (sample w) l
      rw [← f,zero_stretch] at t
      exact (ne_of_lt (pow_pos n) t).elim
    exact f
  have x : stretch (size (stage X j n) n) (S 1) ≤ amt universeSet (sample w) (lo w) n := by
    have t := clopen_le (stageR X j n) (stageL X j n) b stage_open
    apply cancel_stretch (n:=lo w)
    rw [block_full _ l,stretch_swap]
    simp only [show (1:N M) = S 0 from rfl,stretch_s,stretch_zero]
    unfold j at t
    rw [stretch_s,stretch_s] at t
    exact t
  rw [← block_full (sample w) l,stretch_s,← stretch_add]
  exact stretch_lt _ (keep_majority e (fault_bound _ _ _ _ _ _) (strict_quarter y g) x)

end CohenWords.Internal
