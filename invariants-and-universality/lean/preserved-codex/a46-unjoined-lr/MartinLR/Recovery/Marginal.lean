import MartinLR.Recovery.Forward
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
open FirstJump.Majorants.Internal.L2 (list)

theorem marginal_size (d : Region M P) (l : Local n P) :
    size (fun z => P (evenPart z)) (ev n) = stretch (size P n) n := by
  let Q := fun z => P (evenPart z)
  have a : Region M Q := fun x => d (evenD x)
  have b : Local (ev n) Q := fun _ _ p => l _ _ (split_agree p).1
  have t : rows true Q n = (fun _ => size P n) := by
    funext r
    have e : part true Q r = P := by
      funext x
      change P (evenPart (join x r)) = _
      rw [even_join]
    rw [rows,e]
  change size Q (ev n) = _
  rw [pair_mass true a b (list n) rfl,t]
  change accum (fun _ => size P n) (pow n) = _
  exact FirstJump.Coding.Internal.sum_const _ _

theorem marginal_thin (h : Thin P j) : Thin (fun z => P (evenPart z)) j := by
  obtain ⟨U,u,q⟩ := h
  let T := fun n z => stage U j n (evenPart z)
  have d : ChoiceDef M T := fun n z => stageD (RV.const _) (Num.const _) n (evenD z)
  have e : nested T := fun l _ => stage_mono l _
  have l (n) : Local (ev n) (T n) := fun _ _ p =>
    stageL _ _ _ _ _ (split_agree p).1
  have t (n) : Thin (T n) j := by
    apply clopen_thin (fun x => d (Num.const _) x) (l n)
    have w := clopen_price (stageR U j n) (stageL U j n)
      (show Thin (stage U j n) j from ⟨U,u,fun r v => stage_open _ v⟩)
    unfold T
    rw [marginal_size (stageR U j n) (stageL U j n),stretch_swap]
    have a := stretch_mono n w
    rwa [pow,←stretch_assoc 1 n n] at a
  exact (union_price d e (fun _ => (l _).overt) t).sub fun _ v => (covered ..).mp (q _ v)

def Image (r : Real M) (P : Real M → Prop) (c : Real M) :=
  ∃ x, Move (evenPart c) (oddPart c) x r ∧ P x

theorem image_thin (ad : AD M) (h : Strip i r)
    (t : Thin P (cap (S (S i)) +ₙ S j)) : Thin (Image r P) j := by
  obtain ⟨s,p⟩ := separated_aux h
  apply (joint_thin (j:=j) (r:=r) (s:=s) (i:=S (S i)) ad (.inr p) (marginal_thin t)).sub
  rintro c ⟨x,u,v⟩
  obtain ⟨y,b⟩ := move_total (evenPart c) (oddPart c) s
  exact ⟨x,y,u,b,by simpa only [even_join] using v⟩

theorem image_ae (ad : AD M) (h : Strip i r) (u : AE P) :
    AE (fun c => ∀ x, Move (evenPart c) (oddPart c) x r → P x) := by
  intro j
  apply (image_thin (j:=j) ad h (u _)).sub
  intro c t
  apply Classical.byContradiction
  intro z
  exact t fun x a => not_not.mp fun v => z ⟨x,a,v⟩
end Triangle
end MartinLR.Recovery
