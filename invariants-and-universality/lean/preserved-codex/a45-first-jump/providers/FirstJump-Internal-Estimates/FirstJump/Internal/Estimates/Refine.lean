import FirstJump.Internal.Estimates.Canonical
import FirstJump.Majorants.InternalCoding

/-! Refinement by a fresh model block, with exact multiplicities. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal
variable {H : N M → Real M → N M → Fn M}
variable {F : Real M → N M} {p j k : N M}

theorem block_mass (h : Measured F) (v : Window (plus p j) F) :
    mass (fair (plus p j)) F =
      sigma (pow p) (fun i => sigma (pow j) (fun k => F (combine p j i k))) := by
  let c := fair (plus p j)
  let T := fun k i => F (combine p j i k)
  have a : Matrix T := fun k i => h (combineD p j i k)
  apply Card.eq (ticket_card c h)
  apply Card.map (graph_card a (pow j) (pow p)) (ticket_in c p j)
  · rintro _ _ ⟨i,_,hi,⟨k,b,hk,_,rfl⟩,rfl⟩ ⟨u,_,hu,⟨l,z,hl,_,rfl⟩,rfl⟩ e
    rw [ticket_eq,ticket_eq] at e
    obtain ⟨eq1,rfl⟩ := cp_inj e
    obtain ⟨rfl,rfl⟩ := digit_reflect (c₀:=c) rfl hi hk hu hl eq1
    rfl
  intro z
  constructor
  · rintro ⟨i,b,hi,hb,rfl⟩
    let y := point c i
    let u := Grid.digit (fair p) y
    let k := Grid.digit (fair j) (Exit.tail y p)
    have e : Grid.digit c (combine p j u k) = i := by
      apply (Grid.draw_design hi _).mpr
      exact fun i l => (combine_point y p j i l).symm
    refine ⟨cp u (cp k b),⟨u,_,(Grid.digit_get _ _).1,
      ⟨k,b,(Grid.digit_get _ _).1,?_,rfl⟩,rfl⟩,?_⟩
    · change b < F (combine p j u k)
      rw [v _ _ (combine_point y p j)]
      exact hb
    rw [ticket_eq,e]
  rintro ⟨_,⟨i,_,_,⟨k,b,_,hb,rfl⟩,rfl⟩,rfl⟩
  rw [ticket_eq]
  refine ⟨_,b,(Grid.digit_get _ _).1,?_,rfl⟩
  change b < F (point c (Grid.digit c (combine p j i k)))
  rw [v _ _ (point_eq c (combine p j i k))]
  exact hb

theorem late_prefix (h : GridDef H) (d n i : N M) (x r : Real M) :
    mass (fair (pos (Coding.Internal.plan H) (S d))) (column H (S d) n k i x r) =
      mass (fair (pos (Coding.Internal.plan H) d)) (fun t => positive H d n k x r t i) := by
  let a := clock h
  have e := a.advance d
  have u := column_window h (S d) n k i x r
  rw [e] at u ⊢
  rw [block_mass (column_measured h _ _ _ _ _ _) u]
  exact congrArg (sigma _) (funext fun j => (signed h d n k i x r (point (fair _) j)).1.symm)

theorem early_prefix (h : GridDef H) (d n i : N M) (x r : Real M) :
    mass (fair (pos (Coding.Internal.plan H) d)) (fun t => negative H d n k x r t i) =
      stretch (mass (fair (pos (Coding.Internal.plan H) d)) (column H d n k i x r)) (width (Coding.Internal.plan H) d) := by
  let c := fair (pos (Coding.Internal.plan H) d)
  have w (t) : negative H d n k x r t i =
      stretch (column H d n k i x r t) (width (Coding.Internal.plan H) d) := sum_const _ _
  unfold RR.Internal.Listing.Lottery.Shift.Energy.mass
  rw [←sigma_stretch (measured_in c (column_measured h _ _ _ _ _ _))]
  exact congrArg (sigma _) (funext fun j => w _)

end FirstJump.Internal.Estimates
