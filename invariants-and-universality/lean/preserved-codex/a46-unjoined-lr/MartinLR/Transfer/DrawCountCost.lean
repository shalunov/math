import MartinLR.Transfer.ShortWindow
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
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

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)

open CDF.Kernel

variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}
open CDF.Kernel.Mesh

theorem held_lane (p : N M) (T U : Real M) :
    Agree (lane 0 (fill (hold p) T U)) (lane 0 T) p := by
  intro i l
  have e : hold p (cp 0 i) := by rw [hold,lo_cp,hi_cp];exact ⟨rfl,l⟩
  rw [lane_bit,lane_bit,fill_bit (holdD p),ite_eq_left e]

theorem freeze_roll (q j : N M) (T U : Real M) :
    roll J O (fill (hold (rankStart J O q j)) T U) q=roll J O T q :=
  Allocation.read_roll J O ((held_lane _ T U).mono
    (ll (Allocation.after J O q j) (leP _ _)))

theorem freeze_phase (q j : N M) (T U : Real M) :
    Allocation.phase J O (fill (hold (rankStart J O q j)) T U) q j=Allocation.phase J O T q j :=
  Allocation.pair_local (held_lane _ T U)

theorem clopen_weaken {E : Real M → Prop} (d : Region M E) (l : Local n E)
    (h : Thin E m) (b : i≤m) : Thin E i := by
  apply RR.Internal.Reading.clopen_thin d l
  have e := clopen_price d l h
  rw [SignStream.scale] at e ⊢
  exact ll (mul_lle _ (Radius.pow_mono b)) e

theorem deficit (c q : N M) : q+4*(plan c q).s≤6*(plan c q).s := by
  apply Grid.slack (q+2*Walk.exponent c+2*Walk.height c+20)
  change q+4*(q+Walk.exponent c+Walk.height c+10)+_=6*(q+Walk.exponent c+Walk.height c+10)
  grind

include eq

theorem conditioned (key : Computes C.o (IU823FO.bit C.K))
    (f : AtCall J k c x t) (lim : Cut.Limit C.K (cutOf c)) (σ m j : N M) (T : Real M) :
    let O := J.observer B v v' y'
    let q := lo x
    let p := rankStart J O q j
    Thin (fun U => BadDraw J O k c x t σ m j (fill (hold p) T U)) (6*(plan c q).s) := by
  intro O q p
  have iff (U : Real M) :
      BadDraw J O k c x t σ m j (fill (hold p) T U) ↔
        ∃ l z, Allocation.At J O k c q j l z T ∧
          Short J O k c x t l z (Allocation.phase J O T q j) p (look (look σ l) z) m (fill (hold p) T U) := by
    simp only [BadDraw,Allocation.At,p,q,freeze_roll J O,freeze_phase J O]
  by_cases ex : ∃ l z, Allocation.At J O k c q j l z T
  · obtain ⟨l,z,a⟩ := ex
    have d : Usable J k c (lo x) l z := ⟨a.1.1,a.1.2.1,a.2⟩
    have u : span J O.width k≤p := ll (after_observations J O y' f)
      (ll (leP _ _) (ll (Allocation.after J O q j) (leP _ _)))
    have g : Spaced (Allocation.phase J O T q j) (Schedule.lanes (plan c q).s) (Chunks.offset c q) := by
      rw [Allocation.phase,Allocation.scale,node_id J f]
      exact Allocation.spaced _ _ _
    apply (fixed_cost J v v' y' eq key d f lim g u T (look (look σ l) z) m).sub
    intro U h
    obtain ⟨l',z',b,r⟩ := (iff U).mp h
    obtain ⟨rfl,rfl⟩ := Allocation.unique_pick b.1 a.1
    exact r
  apply Shift.empty_price
  intro U h
  obtain ⟨l,z,a,_⟩ := (iff U).mp h
  exact ex ⟨l,z,a⟩

theorem failed_price (key : Computes C.o (IU823FO.bit C.K))
    (f : AtCall J k c x t) (lim : Cut.Limit C.K (cutOf c)) (σ m : N M) :
    Thin (Failed J (J.observer B v v' y') k c x t σ m) (lo x) := by
  let O := J.observer B v v' y'
  let q := lo x
  let s := (plan c q).s
  have b : blocks J q=pow (4*s) := by rw [blocks,node_id J f];rfl
  let A := fun j T => j<blocks J q ∧ BadDraw J O k c x t σ m j T
  have d : ChoiceDef M A := checkedDraw J O y' key k c x t σ m
  apply (Defects.segment_price (P:=A) d (4*s) q 0 ?_).sub
  · rintro T ⟨j,p,r⟩
    unfold Defects.Segment
    rw [←plus_eq,zp]
    exact ⟨j,zle _,by rwa [←b],p,r⟩
  intro j _ p
  rw [←plus_eq,zp,←b] at p
  have r : Region M (BadDraw J O k c x t σ m j) :=
    fun x => (d (Num.const j) x).congr fun _ => ⟨And.right,fun t => ⟨p,t⟩⟩
  have l := badDrawL J O y' key p k c t σ m
  have w := SignStream.freeze (holdD (rankStart J O q j)) r l
    (conditioned J v v' y' eq key f lim σ m j)
  exact (clopen_weaken r l w (deficit c q)).sub fun _ e => e.2

end Book
end Visits
end MartinLR.Transfer
