import MartinLR.Transfer.RankedWords
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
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

namespace Chunks
variable {I U' V' L' H' B' : Γ → N M} {R' : Γ → Real M} {b₀ u₀ r₀ : N M}

def slot (n i : N M) := if pred i<n then pred i else pred n
def serial (n z i : N M) := z*n+slot n i

theorem slotD (n : N M) (i : Num A I) : Num A (fun z => slot n (I z)) :=
  Num.cond (i.pred.lt (Num.const _)) i.pred (Num.const _)

theorem serialD (n z : N M) (i : Num A I) : Num A (fun u => serial n z (I u)) :=
  (Num.const _).add (slotD n i)

theorem slot_lt (h : 0<n) (i : N M) : slot n i<n := by
  unfold slot
  split
  · assumption
  rcases casesN n with rfl|⟨k,rfl⟩
  · exact (ir _ h).elim
  rw [pred_s]
  exact IU823FO.next _

theorem pred_le (h : i≤j) : pred i ≤ pred j := by
  rcases casesN i with rfl|⟨i,rfl⟩
  · rw [pred0];exact zle _
  rcases casesN j with rfl|⟨j,rfl⟩
  · exact (lt0 _ (Sle.mp h)).elim
  rw [pred_s,pred_s]
  exact ltS.mp (Sle.mp h)

theorem slot_mono (n : N M) (h : i≤j) : slot n i≤slot n j := by
  unfold slot
  split
  · rename_i e
    split
    · exact pred_le h
    have v := pred_le (Sle.mpr e)
    rwa [pred_s] at v
  rename_i e
  rw [ite_eq_right (fun l => e (llt (pred_le h) l))]
  exact refl _

theorem slot_strict (h : 0<i) (e : i<j) (b : j≤n) : slot n i < slot n j := by
  rcases casesN i with rfl|⟨i,rfl⟩
  · exact (ir _ h).elim
  rcases casesN j with rfl|⟨j,rfl⟩
  · exact (lt0 _ e).elim
  have r := Sle.mp b
  have p := Sle.mp (ltS.mp e)
  simp only [slot,pred_s,ite_eq_left r,ite_eq_left (IU823FO.trans p r)]
  exact p

def length (k c q m n z i : N M) := len J O k c q m (serial n z i)
def words (k c q m n z : N M) (T : Real M) (i w : N M) :=
  Listed J O k c q m (serial n z i) w T

theorem length_in (k c q m n z : N M) : Inside (length J O k c q m n z) :=
  graph_exists (lenD J O k c q m (serialD n z (Num.norm (V.root M))))

theorem wordsD (k c q m n z : N M) (T : Real M) :
    SeqDef M (words J O k c q m n z T) :=
  fun i w => listedD J O k c q m (serialD n z i) w (RV.const _)

theorem length_mono (h : MonotoneLengths J O k) (p : 0<n)
    (a : ∀ i, i<n → Begun J k c q m (z*n+i)) :
    ∀ i j, i≤j → length J O k c q m n z i ≤ length J O k c q m n z j := by
  intro i j e
  unfold length serial
  rcases slot_mono n e with v|v
  · rw [v]
    exact refl _
  exact len_mono J O h (strictR _ v) (a _ (slot_lt p i)) (a _ (slot_lt p j))

end Chunks
end Visits
end MartinLR.Transfer
