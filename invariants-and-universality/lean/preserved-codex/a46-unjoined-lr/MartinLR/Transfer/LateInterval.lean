import MartinLR.Transfer.AlarmCost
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

theorem alarm_tail (ad : AD M) (key : TLe C.K Y) (y : C.o=IU823FO.bit Y)
    (rand : MartinLof Y T) :
    ∃ b, ∀ i, b<i → Thin (Alarm J O i) i → ¬Alarm J O i T := by
  have h : Computes C.o (IU823FO.bit C.K) := y.symm ▸ (show Computes (IU823FO.bit Y) _ from key)
  have d := extentPC J O y
  have p := alarmPC J O y h
  rw [y] at d p
  exact Test.summable ad d (alarmL J O y) p rand

theorem alarm_free (ad : AD M) (H : Catalogue w) (u : TLe (join w X) Y)
    (a : TLe A₀ Y) (y : C.o=IU823FO.bit Y) (key : TLe C.K Y) (rand : MartinLof Y T) :
    ∃ b, ∀ k, b≤k → ∀ c x t, AtCall J k c x t → ¬Hazard J (J.observer H u a y) k c (lo x) T := by
  let O := J.observer H u a y
  obtain ⟨b,g⟩ := alarm_tail J O ad key y rand
  refine ⟨b,fun k l c x t v => ?_⟩
  obtain ⟨j,r⟩ := v.1
  have p := ll (J.increments k) (asVisit J r).low
  have z := g (lo x) (llt l (Sle.mp p))
  rw [alarmAt J O v] at z
  have h : Computes C.o (IU823FO.bit C.K) := y.symm ▸ (show Computes (IU823FO.bit Y) _ from key)
  exact z (hazard_price J O y h (ordered J H u a y k) (after_observations J O y v) (node_id J v))

def Safe (D T : Real M) (k c x t j l z : N M) :=
  Selected J O D T k c x t j l z ∧
  Signs.Interval (L J O k c (lo x) l z) (names J O k c (lo x) l z T)
    (valid J O k c (lo x) l z T) (Schedule.lanes (plan c (lo x)).s)
    (Chunks.rows c (lo x)) (Chunks.offset c (lo x)) (phase J O T (lo x) j) D

theorem late_interval (ad : AD M) (H : Catalogue w) (u : TLe (join w X) Y)
    (a : TLe A₀ Y) (y : C.o=IU823FO.bit Y) (key : TLe C.K Y) (rand : MartinLof Y T)
    (h : Late J (J.observer H u a y) D T) :
    ∃ b, ∀ k, b≤k → ∃ c x t j l z, Safe J (J.observer H u a y) D T k c x t j l z := by
  let O := J.observer H u a y
  obtain ⟨d,w⟩ := alarm_free J ad H u a y key rand
  obtain ⟨b,p⟩ := late_good J ad H u a y key rand h
  refine ⟨b+d,fun k e => ?_⟩
  obtain ⟨c,x,t,j,l,z,v⟩ := p k (ll (leP _ _) e)
  have g := w k (ll (leQ _ _) e) c x t v.1.1
  refine ⟨c,x,t,j,l,z,v,Chunks.interval J H u a y v ?_ ?_⟩
  · unfold phase scale
    rw [node_id J v.1.1]
    exact spaced _ _ _
  intro m
  exact g ⟨j,v.2.1.2.1,l,z,⟨v.2.1.2.2,fun _ r => begun J O v r⟩,m⟩

theorem safe_residual {F : Real M → M.obj} {Z : Real M} (ad : AD M)
    (key : TLe K Z) (h : Residual F K Z) :
    ∃ w X A a T D, Z=join w X ∧ F Z=degree A ∧
    Marks.RandomMark Z (Hierarchy.joined K) (join a T) ∧
    degree (join Z a)=degree (jump Z) ∧ MartinLof (join Z a) D ∧ TLe D A ∧
    ∃ e, ∃ H : Catalogue w, ∃ C : Course M, ∃ J : Journal C (join w X) e,
      ∃ y : C.o=IU823FO.bit (join (join w X) a), C.K=K ∧
      ∃ b, ∀ k, b≤k → ∃ c x t j l z,
        Safe J (J.observer H (join_l _ _) (join_r _ _) y) D T k c x t j l z := by
  obtain ⟨w,X,A,a,T,D,rfl,v,m,r,d,q,i,H,C,J,y,k,l⟩ := h
  subst K
  exact ⟨w,X,A,a,T,D,rfl,v,m,r,d,q,i,H,C,J,y,rfl,
    late_interval J ad H _ _ y (key.trans (join_l _ _)) (vanLambalgen.mp m.1).2 l⟩

end Allocation
end Visits
end MartinLR.Transfer
