import MartinLR.Transfer.AlarmWindow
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

variable {K' L' R' F' G' W' P' H' T'' : Fn M}

variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

namespace Allocation
open Chunks
variable {p s b₀ : N M} {I U' V' : Γ → N M} {R' : Γ → Real M}

def Checked (k c q j : N M) (T : Real M) :=
  j<blocks J q ∧ Bad J O k c q j T

include y key in
theorem checkedD (k c : N M) (u : span J O.width k ≤ beginAt J O q) :
    ChoiceDef M (Checked J O k c q) := by
  apply Test.internal_event (kon (extent J O q) (o:=C.o))
  · rintro j T U h ⟨v,p⟩
    exact ⟨v,badL J O u v _ _ _ h p⟩
  exact (Check.lt ident.left (kon _)).both
    (badPC J O y key (kon _) (kon _) (kon _) ident.right ident.left)

theorem section_cost (h : MonotoneLengths J O k) (u : span J O.width k ≤ beginAt J O q)
    (a : nodeID J q=c) (j : N M) (T : Real M) :
    let s := (plan c q).s
    let p := start J O q j
    Thin (fun U => Bad J O k c q j (fill (fixed p) T U)) (q+4*s) := by
  intro s p
  have iff (U : Real M) :
      Bad J O k c q j (fill (fixed p) T U) ↔
        ∃ l z, At J O k c q j l z T ∧
          Spacing.Ambiguous (L J O k c q l z) (names J O k c q l z T)
            (fan c q) (Chunks.rows c q) (Schedule.lanes s) (pair p s (lane 0 U)) := by
    have e : Agree (fill (fixed p) T U) T (span J O.width k) :=
      frozenObs (ll u (ll (leP _ _) (after J O q j))) T U
    have z : roll J O (fill (fixed p) T U) q=roll J O T q := read_roll J O (i:=q) (frozenLane (after J O q j) T U)
    have r : phase J O (fill (fixed p) T U) q j = pair p s (lane 0 U) := by
      rw [phase,scale,a]
      exact freshPhase p s T U
    simp only [Bad,Ambiguous,At,names_eq J O e,z,r,s]
  by_cases ex : ∃ l z, At J O k c q j l z T
  · obtain ⟨l,z,t⟩ := ex
    have p₀ := length_mono J O h (fan_pos c q) t.2
    apply (lane_price 0 (conflict_price (length_in J O k c q _ _ z)
      (namesD J O k c q l z T) p₀ c q p)).sub
    intro U b
    obtain ⟨l',z',t',r⟩ := (iff U).mp b
    obtain ⟨rfl,rfl⟩ := unique_pick t'.1 t.1
    exact r
  apply Shift.empty_price
  intro U b
  obtain ⟨l,z,t,_⟩ := (iff U).mp b
  exact ex ⟨l,z,t⟩

include y key in
theorem hazard_price (h : MonotoneLengths J O k) (u : span J O.width k ≤ beginAt J O q)
    (a : nodeID J q=c) :
    Thin (Hazard J O k c q) q := by
  let s := (plan c q).s
  have b : blocks J q=pow (4*s) := by rw [blocks,a];rfl
  have d : ChoiceDef M (Checked J O k c q) := checkedD J O y key k c u
  apply (Defects.segment_price (P:=Checked J O k c q) d (4*s) q 0 ?_).sub
  · rintro T ⟨j,p,r⟩
    unfold Defects.Segment
    rw [←plus_eq,zp]
    exact ⟨j,zle _,p,by rw [b];exact p,r⟩
  intro j _ p
  rw [←plus_eq,zp,←b] at p
  have r : Region M (Bad J O k c q j) :=
    fun x => (d (Num.const j) x).congr fun _ => ⟨And.right,fun t => ⟨p,t⟩⟩
  apply (SignStream.freeze (fixedD (start J O q j)) r (badL J O u p c)
    (section_cost J O h u a j)).sub
  exact fun _ e => e.2

end Allocation
end Visits
end MartinLR.Transfer
