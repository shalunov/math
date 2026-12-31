import Directed.MaskVote
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000

variable {T U : N M → Real M → Real M}

theorem project₁ (h : Produces T) : Produces (fun i x => fstTape (T i x)) := by
  have g := h.get ident.left (ident.right.add ident.right)
  apply g.congr
  intro i x
  let Y := T (lo i) x
  have t := (Computes.self (bitIn Y)).ap (ident.add ident)
  change bit Y (ev (hi i)) = 1 ↔ bit (tape (fun j => bit Y (plus j j))) (hi i) = 1
  rw [t.1.bit_tape,bit_bool]
  rfl

theorem project₂ (h : Produces T) : Produces (fun i x => sndTape (T i x)) := by
  have g := h.get ident.left (ident.right.add ident.right).succ
  apply g.congr
  intro i x
  let Y := T (lo i) x
  have t := (Computes.self (bitIn Y)).ap (ident.add ident).succ
  change bit Y (S (ev (hi i))) = 1 ↔ bit (tape (fun j => bit Y (S (plus j j)))) (hi i) = 1
  rw [t.1.bit_tape,bit_bool]
  rfl

theorem together (h : Produces T) (v : Produces U) :
    Produces (fun i x => join (T i x) (U i x)) := by
  have t := (compDiv (Null M)).ap ident.right
  have z := Check.eq t.right (kon 0)
  apply (((test_check z).both (h.get ident.left t.left)).either
    ((test_check z.neg).both (v.get ident.left t.left))).congr
  intro i x
  rcases parity (hi i) with ⟨j,e|e⟩
  · simp only [e,div_even,hi_cp,lo_cp,not_true_eq_false,false_and,or_false,true_and]
    exact iff_of_eq (congrArg (· = 1) ((join_spec _ _ _).1).symm)
  simp only [e,div_odd,hi_cp,lo_cp,nz,false_and,false_or,not_false_eq_true,true_and]
  exact iff_of_eq (congrArg (· = 1) ((join_spec _ _ _).2).symm)

def childPair (r : Op M) (s : N M) (x : Real M) :=
  join (applyAt r s (fstTape x)) (applyAt r s (sndTape x))

theorem child_pair (r : Op M) (h : Produces T) (d : Computes (Null M) a) :
    Produces (fun i x => childPair r (a i) (T i x)) :=
  together ((project₁ h).op r d) ((project₂ h).op r d)

def zeroQuery (k : N M) (x : Real M) :=
  ∃ t, IU823FO.bx (lo t) (hi t) = k ∧ bit (fstTape x) (cp 0 (lo t)) = 1 ∧
    bit (sndTape x) (cp 0 (hi t)) = 1

theorem zero_query (h : Produces T) (u : Computes (Null M) a) :
    Test (fun i x => zeroQuery (a i) (T i x)) := by
  apply Test.ex (F:=fun i t x => IU823FO.bx (lo t) (hi t) = a i ∧
    bit (fstTape (T i x)) (cp 0 (lo t)) = 1 ∧ bit (sndTape (T i x)) (cp 0 (hi t)) = 1)
  apply (test_check (Check.eq (ident.right.left.bx ident.right.right) (u.ap ident.left))).both
  exact ((project₁ h).get ident.left ((kon 0).pair ident.right.left)).both
    ((project₂ h).get ident.left ((kon 0).pair ident.right.right))

theorem zero_exact (X Y : Real M) (k : N M) :
    zeroQuery k (join (Listing.graph X) (Listing.graph Y)) ↔
    IU823FO.bx (bit X 0) (bit Y 0) = k := by
  simp only [zeroQuery,fst_join,snd_join,Consumer.graph_spec,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,l,x,y⟩
    rwa [x,y]
  exact fun h => ⟨cp (bit X 0) (bit Y 0),by rw [lo_cp,hi_cp];exact h,
    (lo_cp _ _).symm,(hi_cp _ _).symm⟩

end MaskRead

end Directed
