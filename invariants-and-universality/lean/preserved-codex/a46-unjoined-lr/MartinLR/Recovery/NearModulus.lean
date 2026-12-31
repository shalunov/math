import MartinLR.Recovery.Signal
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

open FirstJump.Coding.Internal (Later finite_later Binary)
variable {o R R' u' r' s' y' : Real M} {e g m : N M} {R₀ T Y : Γ → Real M}

variable {F : N M → Real M → Prop}

theorem near_mono (h : NearFull P w) (e : ∀ s, P s → Q s) : NearFull Q w := by
  obtain ⟨U,k,b,t⟩ := h
  exact ⟨U,k,fun s v u => e s (b s v u),t⟩

theorem near_compact (h : NearFull P w)
    (a : ChoiceDef M F) (v : nested F) (q : Inside d) (l : ∀ i, Local (d i) (F i))
    (p : ∀ z, P z → ∃ n, F n z) : ∃ n, NearFull (fun z => P z ∧ F n z) w := by
  obtain ⟨U,k,b,t⟩ := h
  let T := fun n z => ¬Agree (sample w) z (lo w) ∨ F n z
  have r : ChoiceDef M T := fun n z =>
    (agreeD (RV.const _) z (Num.const _)).neg.or (a n z)
  have e : nested T := fun y z => Or.imp_right (v y z)
  have f : Inside (fun n => plus (lo w) (d n)) :=
    graph_exists ((Num.const _).add ((FnV.fixed q).call (Num.norm (V.root M))))
  have u (n : N M) : Local (plus (lo w) (d n)) (T n) := by
    intro x y g
    apply Or.imp _ (l n x y (g.mono (leQ ..)))
    exact fun s a => s fun i p => (a i p).trans (g i (tll p (leP ..))).symm
  have c (z) (g : ¬OpenAt U 0 z) : ∃ n, T n z := by
    by_cases y : Agree (sample w) z (lo w)
    · obtain ⟨n,s⟩ := p z (b z y g)
      exact ⟨n,.inr s⟩
    exact ⟨0,.inl y⟩
  obtain ⟨n,h⟩ := closed_modulus r e f u c
  exact ⟨n,U,k,fun z y g => ⟨b z y g,(h z g).resolve_left (not_not.mpr y)⟩,t⟩

theorem inner_modulus (a : Finite.Implements (join o R) e (bit r))
    (h : NearFull (fun s => level (join r s) g n y) w) :
    ∃ m, NearFull (fun s => Signal o e g n m R s y) w := by
  let F := fun m s => Signal o e g n m R s y
  have v : ChoiceDef M F :=
    fun m s => signalD o e g n m (RV.const _) s (RV.const _)
  have b : nested F := fun l _ p => signal_mono p l
  have q : Inside (id : N M → N M) := graph_exists (Num.norm (V.root M))
  obtain ⟨m,t⟩ := near_compact h v b q
    (fun _ _ _ u p => signal_extends p (refl _) (fun _ _ => rfl) u (fun _ _ => rfl))
    (fun s => (signal_spec a _ _ s y).mp)
  exact ⟨m,near_mono t (fun _ z => z.2)⟩

end Triangle
end MartinLR.Recovery
