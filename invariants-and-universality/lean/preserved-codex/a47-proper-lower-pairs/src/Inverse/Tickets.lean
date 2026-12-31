import Inverse.Board
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

/-- Same formula as FirstJump.Prescribed.Internal.OneGeneric in the
published Native source. The corresponding .olean is not a warm root. -/
def OneGeneric (B G : Real M) :=
  ∀ p W, Computes (bit B) p → Enumerates p W → ∀ j,
    OpenAt W j G ∨ ∃ n, ∀ x, Agree G x n → ¬ OpenAt W j x

def lengthAt (j w : N M) := S (S (plus j w))

/-- Each successful ticket records an extension of the input cylinder w,
a computation certificate whose use is covered, and one output word. -/
def Ticket (B : Real M) (e j w t : N M) :=
  lo w ≤ lo (lo t) ∧ InCyl (sample (lo t)) w ∧
  lo (lo (hi t)) ≤ lo (lo t) ∧ lo (hi (hi t)) = lengthAt j w ∧
  Finite.Verified (join B (sample (lo t))) (lo (hi t)) ∧
  Finite.Row (lo (hi t)) e (lengthAt j w) (hi (hi t))

theorem extend_join (B : Real M) (h : Agree X Y n) : Agree (join B X) (join B Y) n := by
  intro j l
  rcases parity j with ⟨i,rfl|rfl⟩
  · exact ((join_spec B X i).1).trans (join_spec B Y i).1.symm
  exact ((join_spec B X i).2.trans
    (h _ (llt (ll (leP _ _) (.inr (next _))) l))).trans (join_spec B Y i).2.symm

theorem sampleTable (B : Real M) (v : Computes (bit B) a) (u : Computes (bit B) b) :
    Check (bit B) (fun t => Finite.Verified (join B (sample (a t))) (b t)) := by
  let f t := Cyl (join B (sample (a t))) (lo (b t))
  have p : Computes (bit B) f := by
    apply Computes.tab (r:=fun t => bit (join B (sample (a t)))) u.left
    let d := (compDiv (bit B)).ap ident.right
    apply (d.right.ifz ((Computes.self (bitIn B)).ap d.left)
      (samplePC (v.ap ident.left) d.left)).cong
    intro i
    rcases parity (hi i) with ⟨j,l|l⟩
    · simp only [l,div_even,lo_cp,hi_cp,ite_true]
      exact (join_spec B (sample (a (lo i))) j).1.symm
    simp only [l,div_odd,lo_cp,hi_cp,ite_eq_right nz]
    exact (join_spec B (sample (a (lo i))) j).2.symm
  exact (Joint.table_check p u).congr fun i =>
    (Joint.verified_local (agreeCyl (sample_mem (f i)))).symm

theorem ticketPC (B : Real M) (e : N M) (r : Computes (bit B) a)
    (s : Computes (bit B) b) (v : Computes (bit B) c) :
    Check (bit B) (fun i => Ticket B e (a i) (b i) (c i)) := by
  have n := (r.add s).succ.succ
  exact (Check.le s.left v.left.left).both ((inCylPC v.left s).both
    ((Check.le v.right.left.left v.left.left).both ((Check.eq v.right.right.left n).both
    ((sampleTable B v.left v.right.left).both
      (Finite.rowPC v.right.left (kon e) n v.right.right)))))

theorem ticket_sound (h : Ticket B e j w t) (v : InCyl G (lo t)) :
    Finite.Out (join B G) e (lengthAt j w) (hi (hi t)) :=
  ⟨_,(Joint.verified_local ((extend_join B ((sample_mem _).same v)).mono h.2.2.1)).mp
    h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem ticket_possible (u : Finite.Implements (join B G) e (Cyl Z))
    (a : InCyl G w) (j : N M) : ∃ t, Machine.Smallest (Ticket B e j w) t := by
  apply Machine.least ((ticketPC B e (kon j) (kon w) ident).localPred (Num.norm (V.root M)))
  obtain ⟨t,d,v⟩ := (u (lengthAt j w) _).mpr rfl
  let n := plus (lo t) (lo w)
  let s := Cyl G n
  have h := agreeCyl (sample_mem s)
  refine ⟨cp s (cp t (Cyl Z (lengthAt j w))),?_⟩
  simp only [Ticket,lo_cp,hi_cp,s,Cyl,lo_tab]
  exact ⟨leQ _ _,a.transfer (h.mono (leQ _ _)),leP _ _,trivial,
    (Joint.verified_local ((extend_join B h).mono (leP _ _))).mp d,v⟩

end Inverse
