import MartinLR.Recovery.AlternativeCone
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

open Listing.Lottery.Shift
variable {h : Real M}

open Listing.Lottery (Coins pile pile_card)
open Listing.Lottery.Grid (digit digit_get digitD draw_design)
open Listing.Lottery.Shift.Energy (Measured Window point_eq point_id pointD)
open FirstJump.Coding.Internal (fair)
variable {φ : Real M → N M} {δ : N M}

def fairSum (p : N M) (φ : Real M → N M) :=
  accum (fun i => φ (point (fair p) i)) (pow p)

def blockSum (p j : N M) (φ : Real M → N M) (i : N M) :=
  accum (fun l => φ (combine p j i l)) (pow j)

theorem block_in (a : Measured φ) (p j : N M) : Inside (blockSum p j φ) :=
  partial_in (T:=fun i k => φ (combine p j i k)) (fun i k => a (combineD p j i k)) _

theorem split_sum_fair (a : Measured φ) (b : Window (plus p j) φ) :
    fairSum (plus p j) φ = accum (blockSum p j φ) (pow p) := by
  let c := fair (plus p j)
  let T := fun i => pile (pow j) (fun k z => z < φ (combine p j i k))
  have t : SeqDef M T := by
    intro Γ A I J i z
    apply D.exN
    apply D.exN
    let k := (Num.norm (V.last A)).up
    let y := Num.norm (V.last A.up)
    exact (k.lt (Num.const _)).and ((y.lt (a (combineD p j i.up.up k))).and
      (z.up.up.eq (k.cp y)))
  have q (i) : Card (T i) (blockSum p j φ i) :=
    pile_card (R:=fun k z => z < φ (combine p j i k))
      (fun k z => z.lt (a (combineD p j (Num.const _) k)))
      (row_in (T:=fun i k => φ (combine p j i k)) (fun i k => a (combineD p j i k)) i)
      (fun _ _ => Listing.segment_card _)
  apply Card.eq (Energy.ticket_card c a)
  apply Card.map (pile_card t (block_in a p j) (fun i _ => q i)) (ticket_in c p j)
  · rintro _ _ ⟨i,_,hi,⟨k,b,hk,_,rfl⟩,rfl⟩ ⟨u,_,hu,⟨l,z,hl,_,rfl⟩,rfl⟩ e
    rw [ticket_eq,ticket_eq] at e
    obtain ⟨eq1,rfl⟩ := cp_inj e
    obtain ⟨rfl,rfl⟩ := digit_reflect (c₀:=c) (p:=p) (j:=j) rfl hi hk hu hl eq1
    rfl
  intro z
  constructor
  · rintro ⟨i,b₀,hi,hb,rfl⟩
    let y := point c i
    let u := digit (fair p) y
    let k := digit (fair j) (Exit.tail y p)
    have e : digit c (combine p j u k) = i := by
      apply (draw_design hi _).mpr
      exact fun i l => (combine_point y p j i l).symm
    refine ⟨cp u (cp k b₀),⟨u,_,(digit_get _ _).1,⟨k,b₀,(digit_get _ _).1,?_,rfl⟩,rfl⟩,
      by rw [ticket_eq,e]⟩
    change b₀ < φ (combine p j u k)
    rwa [show φ (combine p j u k) = φ y from b _ _ (combine_point y p j)]
  rintro ⟨_,⟨i,_,hi,⟨k,z,hk,hb,rfl⟩,rfl⟩,rfl⟩
  rw [ticket_eq]
  refine ⟨_,z,(digit_get _ _).1,?_,rfl⟩
  change z < φ (point c (digit c (combine p j i k)))
  rw [b _ _ (point_eq c (combine p j i k))]
  exact hb

end MartinLR.Recovery.Hidden
