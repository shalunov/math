import CohenInternal.MixedBudget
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

theorem block_full (A : Real M) (h : k ≤ n) :
    stretch (amt universeSet A k n) k = pow n := by
  have b : size (onBlock universeSet A k) k = 1 := by
    apply Card.value
    apply Card.one (a:=Cyl A k)
    intro w
    constructor
    · rintro ⟨x,rfl,y,_⟩
      exact (cyl_eq y).symm
    rintro rfl
    exact ⟨A,rfl,fun _ _ => rfl,trivial⟩
  obtain ⟨v,rfl⟩ := apart h
  rw [amt,size_scale (blockR (univR M) A k) (blockL (univL k) _ (refl _)),
    stretch_swap,b,pow,stretch_assoc]

theorem large_remainder {a b : N M} (y : 0 < plus a b)
    (v : plus (stretch (times (factor100 M) a) k) (plus a b) ≤ stretch (plus a b) k) :
    plus a b < plus b b := by
  apply (split_lt _ _).resolve_right
  intro t
  have r : b ≤ a := by
    apply (split_lt _ _).resolve_left
    intro h
    have e := strictR b h
    rw [comm b a] at e
    exact nlt t e
  have h := strictR (stretch (times (factor100 M) a) k) y
  rw [p0] at h
  have x := ll (monoR a r) (double_le_factor a)
  exact nlt (stretch_mono k x) (tll h v)

theorem left_larger (U : Real M) (w k : N M)
    (g : plus (stretch (times (factor100 M) (amt (stage U 0 n) (sample w) (lo w) n)) k)
        (amt universeSet (sample w) (lo w) n) ≤
      stretch (amt universeSet (sample w) (lo w) n) k)
    (l : lo w ≤ n) : pow n < stretch (amt (leftIn U n) (sample w) (lo w) n) (S (lo w)) := by
  have e : amt universeSet (sample w) (lo w) n =
      plus (amt (stage U 0 n) (sample w) (lo w) n) (amt (leftIn U n) (sample w) (lo w) n) := by
    apply size_add (blockR (stageR _ _ _) _ _) (blockR (leftR _ _) _ _)
      (blockL (stageL _ _ _) _ l) (fun _ h y => y.2 h.2)
    intro x
    exact ⟨fun v => (em (stage U 0 n x)).imp (fun a => ⟨v.1,a⟩) (fun b => ⟨v.1,b⟩),
      fun v => ⟨v.elim And.left And.left,trivial⟩⟩
  have y : 0 < amt universeSet (sample w) (lo w) n := by
    rcases zle (amt universeSet (sample w) (lo w) n) with f|f
    · have t := block_full (sample w) l
      rw [← f,zero_stretch] at t
      exact (ne_of_lt (pow_pos n) t).elim
    exact f
  rw [← block_full (sample w) l,stretch_s,← stretch_add]
  rw [e] at g y ⊢
  exact stretch_lt _ (large_remainder y g)

end CohenWords.Internal
