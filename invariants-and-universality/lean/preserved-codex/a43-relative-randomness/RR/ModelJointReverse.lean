import RR.ModelRectCover
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

open Reading
variable {U W r : Real M} {a' : Real M} {t l b : N M}
variable {B : Bi M} {G : Real M → Prop} {H : Real M → Real M}

theorem slack_half {u v : N M} (h : stretch v (S b) ≤ u) : Slack b 1 u v := by
  rw [Slack,show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero,stretch_s,stretch_zero]
  rw [stretch_s] at h
  exact monoL u h

theorem upper_closed (h : ¬ High B i x m)
    (q : ∀ z, ¬OpenAt W 0 z → ∀ y, bit (B z y) i = 1) :
    Cut true W (S (precision i)) x m := by
  apply byContradiction
  intro bad
  obtain ⟨U,p,u⟩ := lift_source W
  apply h
  refine ⟨U,1,fun z y e => p z (byContradiction fun v => e (q z v y)) y,fun n l => ?_⟩
  have v := partition l (leftR W n) (leftL W n) x
  have e : (fun y => ¬leftIn W n y) = stage W 0 n := by
    funext y
    exact propext not_not
  rw [e] at v
  have a := arithmetic (b:=S (precision i)) v (fun r => bad ⟨n,zle _,l,r⟩)
  apply slack_half
  have b := stretch_mono n a
  rw [stretch_swap] at b
  exact ll (stretch_mono _ (rect_upper (stageR W 0 n) (u n) x m)) b

theorem high_margins {R : Real M} (e : ∀ x, G x → ∀ y, B x y = H x)
    (r : ∀ i m x, Trigger R i m x ↔ High B i x m) : Margins G H R := by
  constructor
  · intro i a m W t q
    apply lower_closed ((r _ _ _).mp t)
    intro x w y
    rw [e x (q x w).1 y]
    exact (q x w).2
  intro i a m W t q
  apply upper_closed (fun u => t ((r _ _ _).mpr u))
  intro x w y
  rw [e x (q x w).1 y]
  exact (q x w).2

theorem joint_reverse (ad : AD M) (u : Region M G) (v : MapD H) (d : BiD B)
    (e : ∀ x, G x → ∀ y, B x y = H x) :
    ∃ R, (∀ i m x, Trigger R i m x ↔ High B i x m) ∧
      Thin (fun x => G x ∧ run (decode M) (join R (graph x)) ≠ H x) (S (S 1)) := by
  obtain ⟨R,r⟩ := high_record d
  exact ⟨R,r,reverse ad u v (high_margins e r)⟩

end Lottery

end Listing
end RR.Internal
