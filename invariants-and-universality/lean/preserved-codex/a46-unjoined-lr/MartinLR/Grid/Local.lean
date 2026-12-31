import MartinLR.Grid.Transcript
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 360000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Journal
variable (J : Journal C (join w X) e)

variable {D A₀ T : Real M} {clock b' Q : Fn M} {H' : Catalogue w}

variable {T' : Real M}
theorem raw_eq (O : Observations Y) (i : N M)
    (v : ∀ j, j ≤ O.a i → j ≤ O.n i → ∀ l, O.n i ≤ l → l ≤ O.stop i → ∀ b,
      O.accepts (O.address i T) j l b ↔ O.accepts (O.address i T') j l b) :
    O.clopen.raw i T = O.clopen.raw i T' := by
  have eq (b) : O.seen (O.address i T) b ↔ O.seen (O.address i T') b := by
    unfold Observations.seen
    rw [show lo (O.address i T) = i from lo_cp _ _,show lo (O.address i T') = i from lo_cp _ _]
    exact exists_congr fun j => and_congr_right fun a => and_congr_right fun p =>
      exists_congr fun l => and_congr_right fun y => and_congr_right fun z =>
        v j (ltS.mp a) p l z (ltS.mp y) b
  have matchFlag (j) : O.flag (cp (O.address i T) j) = O.flag (cp (O.address i T') j) := by
    have h : O.atIndex (O.address i T) j = O.atIndex (O.address i T') j := by
      simp only [Observations.atIndex,Observations.address,lo_cp]
    simp only [Observations.flag,lo_cp,hi_cp,h,eq]
  change O.list (O.address i T) = O.list (O.address i T')
  rw [Observations.list,Observations.list,show lo (O.address i T) = i from lo_cp _ _,
    show lo (O.address i T') = i from lo_cp _ _]
  simp only [Lex.scan,matchFlag]

theorem hit_local (u : TLe (join w X) Y) (a : TLe A₀ Y) (y : C.o = IU823FO.bit Y)
    (eq : C.g = lists H'.rows X) (l : i < J.last k)
    (v : ∀ r, recorded (lo r) (J.backlog k (S i)) → IU823FO.bit T r = IU823FO.bit T' r)
    (word : N M) :
    let O := J.observer H' u a y
    O.clopen.hit ((J.board k).idAt i) word T ↔ O.clopen.hit ((J.board k).idAt i) word T' := by
  intro O
  let d := (J.board k).idAt i
  suffices O.clopen.raw d T = O.clopen.raw d T' by rw [Clopen.hit,Clopen.hit,this]
  apply raw_eq
  intro j p b m s z w'
  have cap : H'.use (Catalogue.keyAt X (O.n d) j m) ≤ O.width d := H'.covers X p b s z
  have h := J.header_values u a y H' (le_of_lt l)
  have get (r) (c : contains (H'.rows (Catalogue.keyAt X (O.n d) j m)) (lo r)) :
      recorded (lo r) (J.backlog k (S i)) := by
    apply (J.support_step eq l _).mpr
    change O.n d = (J.board k).len i ∧ O.stop d = J.stopAt k i ∧ O.a d = (J.board k).lim ∧ _ at h
    rw [h.1] at c b s
    rw [h.2.1] at z
    rw [h.2.2.1] at p
    exact .inr ⟨m,s,z,j,b,p,c⟩
  have e' := H'.equal (Catalogue.keyAt X (O.n d) j m)
    (T:=sample (Cyl T (O.width d))) (T':=sample (Cyl T' (O.width d)))
    (fun r q c => ((agreeCyl (sample_mem (Cyl T (O.width d))) r (tll q cap)).symm.trans
      ((v r (get r c)).trans (agreeCyl (sample_mem (Cyl T' (O.width d))) r (tll q cap))))) w' A₀
  unfold Observations.accepts Observations.address
  change H'.readTable _ _ _ _ = 1 ↔ H'.readTable _ _ _ _ = 1
  simp only [Catalogue.readTable,lo_cp,hi_cp]
  exact congrArg (fun x => x = (1:N M)) e' |> Iff.of_eq
end Journal
end Schedule.Replay
end MartinLR.Grid
