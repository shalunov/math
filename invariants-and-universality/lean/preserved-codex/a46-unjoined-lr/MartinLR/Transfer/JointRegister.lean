import MartinLR.Transfer.RankRegister
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 370000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

open Visits.Binary
variable {p d a t : N M}

def field (U : N M → Prop) (n m p d i : N M) := selects p d i ∨ range U n m i
def off (U : N M → Prop) (n m p d : N M) (T T' : Real M) (l : N M) :=
  ∀ i, i<l → ¬field U n m p d i → IU823FO.bit T i=IU823FO.bit T' i

def valPair (K : Real M) (U : N M → Prop) (n m p d : N M) (T : Real M) :=
  reading p d T*Mesh.count m (tally U n)+encode K U n m T
def assign (K : Real M) (U : N M → Prop) (n m p d a : N M) (T : Real M) :=
  let z := halves (Mesh.count m (tally U n)) a
  insertAt p d (lo z) (put K U n m (hi z) T)

theorem valD (K : Real M) (e : LocalPred M U) (n m p d : N M) (x : RV A X') :
    Num A (fun z => valPair K U n m p d (X' z)) :=
  (timesD (readingD p d x) (Num.const _)).add (encodeD K e _ _ x)

theorem assignD (K : Real M) (e : LocalPred M U) (n m p d : N M) (a : Num A I) (x : RV A X') :
    RV A (fun z => assign K U n m p d (I z) (X' z)) :=
  let h := halvesD (Mesh.count m (tally U n)) a
  insertD p d h.lo (putD K e n m h.hi x)

theorem val_bound (K : Real M) (U : N M → Prop) (n m p d : N M) (T : Real M) :
    valPair K U n m p d T < pow d*Mesh.count m (tally U n) :=
  index_lt (rank_bound _ _) (Mesh.size _ _ _)

theorem assign_bit (K : Real M) (e : LocalPred M U) (n m p d a : N M)
    (T : Real M) (i : N M) :
    let z := halves (Mesh.count m (tally U n)) a
    IU823FO.bit (assign K U n m p d a T) i =
      if selects p d i then IU823FO.bit (sectionOf d (lo z)) (IU823FO.cut (hi i) p)
      else if range U n m i then IU823FO.bit (array m (tally U n) (hi z)) (cp (place K U n (lo i)) (hi i))
      else IU823FO.bit T i := by
  intro z
  simp only [assign,insert_bit,put,write_bit K e,z]

theorem assign_off (K : Real M) (e : LocalPred M U) (n m p d a : N M)
    (T : Real M) (l : N M) : off U n m p d T (assign K U n m p d a T) l := by
  intro i _ g
  rw [assign_bit K e,ite_eq_right (fun t => g (.inl t)),ite_eq_right (fun t => g (.inr t))]

theorem assign_same (K : Real M) (e : LocalPred M U)
    (v : off U n m p d T T' l) (a : N M) :
    Agree (assign K U n m p d a T) (assign K U n m p d a T') l := by
  intro i b
  rw [assign_bit K e,assign_bit K e]
  split
  · rfl
  split
  · rfl
  exact v _ b (fun z => z.elim (by assumption) (by assumption))

theorem val_local (v : Full K) (e : LocalPred M U) (u : cp n m≤l)
    (q : cp 0 (p+d)≤l) (b : Agree T T' l) :
    valPair K U n m p d T=valPair K U n m p d T' := by
  rw [valPair,valPair,reading_local q b,view_local v e u b]

theorem val_assign (v : Full K) (e : LocalPred M U) (g : ¬U 0)
    (b : a<pow d*Mesh.count m (tally U n)) (p : N M) (T : Real M) :
    valPair K U n m p d (assign K U n m p d a T)=a := by
  obtain ⟨r,x,j,w,rfl⟩ := decompose b
  simp only [assign,halves_eq w,lo_cp,hi_cp,valPair,read_insert p x]
  apply congrArg (fun i => r*Mesh.count m (tally U n)+i)
  apply Eq.trans _ (written v e w T)
  apply pack_eq
  intro i t y l
  have h : ¬selects p d (cp (row K U n i) y) := by
    intro u
    have q := u.1
    rw [lo_cp] at q
    exact g (q ▸ (locate v e t).1)
  rw [lane_bit,lane_bit,extract_bit K e,extract_bit K e,lo_cp,hi_cp,insert_bit,ite_eq_right h]

theorem val_restore (v : Full K) (e : LocalPred M U)
    (b : field U n m p d i) (T T' : Real M) :
    IU823FO.bit (assign K U n m p d (valPair K U n m p d T) T') i = IU823FO.bit T i := by
  have w : encode K U n m T<Mesh.count m (tally U n) := Mesh.size _ _ _
  simp only [assign,valPair,halves_eq w,lo_cp,hi_cp]
  by_cases h : selects p d i
  · exact read_restore h _ _
  rw [insert_bit,ite_eq_right h]
  exact restored v e (b.resolve_left h) _ _

end Register
end MartinLR.Transfer
