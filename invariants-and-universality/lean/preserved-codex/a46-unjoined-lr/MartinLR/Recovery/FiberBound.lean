import MartinLR.Recovery.Exchange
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

def address (n : N M) (x : Real M) := FirstJump.Coding.Internal.slot n (Cyl x n)

theorem addressD (n : Num A I) (x : RV A X) :
    Num A (fun z => address (I z) (X z)) :=
  FirstJump.Coding.Internal.slotD n (cylD x n)

theorem address_point (p : i < pow n) : address n (point (list n) i) = i := by
  have h : Level n (word n i) := ((words_spec n).2 _).mpr ⟨i,p,rfl⟩
  have t : Cyl (sample (word n i)) n = word n i := by
    obtain ⟨x,e⟩ := h
    rw [e]
    exact (cyl_eq (agreeCyl (sample_mem _))).symm
  unfold address
  change FirstJump.Coding.Internal.slot n (Cyl (sample (word n i)) n) = _
  rw [t,slot_word p]

def Over (f : Fn M) (n B d : N M) (x : Real M) :=
  pow B < stretch (f (address n x)) d

theorem markov (a : Inside f) (h : stretch (accum f (pow n)) (plus d k) ≤
    stretch (pow n) B) : Thin (Over f n B d) k := by
  let P := Over f n B d
  have r : Region M P := fun x => (Num.const _).lt
    (stretchD ((FnV.fixed a).call (addressD (Num.const _) x)) (Num.const _))
  have l : Local n P := by
    intro x y w
    unfold P Over address
    rw [cyl_eq w]
    exact id
  let X := fun i => ind P (point (list n) i)
  have p : Inside X := measured_in (list n) (indM r)
  have e : accum X (pow n) = size P n := ind_mass (list n) r l
  have u : stretch (size P n) B ≤ stretch (accum f (pow n)) d := by
    rw [←e,←sum_scale p,←sum_scale a]
    apply sum_le (scale_in p B) (scale_in a d)
    intro i t
    dsimp only [X,ind]
    split
    · have y : Over f n B d (point (list n) i) := ‹_›
      rw [Over,address_point t] at y
      exact le_of_lt y
    rw [zero_stretch]
    exact zle _
  apply clopen_thin r l
  rw [stretch_assoc] at h
  apply cancel_stretch (n:=B)
  rw [stretch_swap]
  exact ll (stretch_mono k u) h

theorem fiber_bound (a : Inside f) (b : Inside g)
    (h : stretch (accum f N₀) (plus d k) ≤ stretch (pow n) B) :
    Thin (Over (fun j => accum (weighted f g j) N₀) n B d) k :=
  markov (partial_in (weightedD a b) N₀)
    (ll (stretch_mono _ (group_bound a b _ _)) h)
end MartinLR.Recovery.Hidden
