import MartinLR.Transfer.BinaryDraw
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Binary
variable {h d p r' : N M} {P : N M → Prop}

def encode (p d h w : N M) :=
  cp (Cubical.rank (sample w) p) (cp (draw p d h (sample w)) 0)

theorem encodeIn (p d h : N M) : Inside (encode p d h) :=
  let x := sampleD (Num.norm (V.root M))
  graph_exists ((rankD x (Num.const _)).cp ((drawD _ _ _ x).cp (Num.const _)))

theorem encode_eq (u : Level (p+h*d) i) (v : Level (p+h*d) j)
    (q : encode p d h i=encode p d h j) : i=j := by
  obtain ⟨x,rfl⟩ := u
  obtain ⟨y,rfl⟩ := v
  have b := cp_inj q
  have r := recover_draw b.1 (cp_inj b.2).1
  exact ((cyl_eq (agreeCyl (sample_mem _))).trans (cyl_eq r)).trans
    (cyl_eq (agreeCyl (sample_mem _))).symm

theorem count (g : LocalPred M P) (p d h : N M) :
    IU821FO.size (fun T => P (draw p d h T)) (p+h*d) ≤
      pow p*totalWords (pow d) h (fun w => Grid.bit (P w)) := by
  let f := fun w => Grid.bit (M:=M) (P w)
  let n := totalWords (pow d) h f
  have u : Inside f := graph_exists (Grid.bitD (g (Num.norm (V.root M))))
  have a : Region M (fun T => P (draw p d h T)) := fun v => g (drawD p d h v)
  have b : SeqDef M (fun _ => tokens (pow d) h f) :=
    fun _ j => tokensD _ (Num.const _) (FnV.fixed u) j
  have v := pile_card (n:=pow p) b (inside_const n) (fun _ _ => tokens_card _ _ u)
  rw [sum_const] at v
  apply (size_card a _).le v (encodeIn p d h)
  · rintro _ ⟨x,rfl,e⟩
    let y := sample (Cyl x (p+h*d))
    have t : P (draw p d h y) := by
      rw [←local_draw (show Agree x y _ from agreeCyl (sample_mem _))]
      exact e
    refine ⟨_,_,rank_bound y p,⟨_,0,valid p d h y,?_,rfl⟩,rfl⟩
    rw [show f (draw p d h y)=1 from Grid.bit_eq t]
    exact one_pos
  · rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩ e
    exact encode_eq ⟨x,rfl⟩ ⟨y,rfl⟩ e

theorem price (g : LocalPred M P) (p d h : N M)
    (v : pow n*totalWords (pow d) h (fun w => Grid.bit (P w)) ≤ volume (pow d) h) :
    Thin (fun T => P (draw p d h T)) n := by
  apply Reading.clopen_thin (n:=p+h*d) (fun y => g (drawD p d h y))
    (fun _ _ a => by rw [local_draw a];exact id)
  apply ll (stretch_mono _ (count g p d h)) _
  rw [SignStream.scale,powPlus]
  rw [volume_pow] at v
  rw [show ∀ c : N M, pow p*c*pow n=pow p*(pow n*c) by intros;grind]
  exact mul_lle _ v

end Binary
end Visits
end MartinLR.Transfer
