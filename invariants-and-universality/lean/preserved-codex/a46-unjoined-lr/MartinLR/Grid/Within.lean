import MartinLR.Grid.Lineage
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 330000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Journal
variable (J : Journal C U e)

theorem left_time (l : i ≤ J.last k) :
    First U e ((J.board k).depth i) ((J.board k).left i) (leftAt C.f (J.row k i)) :=
  (guarded J.crossed _ _).2 (J.known l).1

theorem right_time (l : i < J.last k) :
    First U e ((J.board k).depth i) (S ((J.board k).left i)) (rightAt C.f (J.row k i)) :=
  (guarded J.crossed _ _).2 (Sle.mpr ((J.transcript k).1.2.2 _ l).2)

theorem all_times (l : i ≤ k) (v : j ≤ J.last i) :
    C.P.Times C.f C.g (J.choices k) i j (leftAt C.f (J.row i j)) := by
  have t := J.left_time v
  constructor
  · rw [J.points l]
    exact ⟨first_pos t,refl _⟩
  intro b g
  rw [J.points l]
  have a := J.right_time (tll g v)
  have z := J.left_time (le_of_lt (tll g v))
  have d := first_before ((J.known v).2.2.2.2.2 b g).1 a t
  exact ⟨⟨first_pos z,ll (first_before (stretch_mono _ (le_of_lt (IU823FO.next _))) z a) d⟩,first_pos a,d⟩

/-- All earlier positive computations, including complete support queries,
are bounded by the current crossing and hence the requested length. -/
theorem within (v : j ≤ J.last k) :
    C.P.Within C.f C.g (J.choices k) k j ((J.board k).len j) := by
  have b : leftAt C.f (J.row k j) ≤ (J.board k).len j := (length_rule _ _ _).2.2
  refine ⟨fun i y => ?_,(J.all_times (refl _) v).up b⟩
  rw [J.choices_at y]
  exact (J.all_times (le_of_lt y) (refl _)).up
    (ll (first_before (J.earlier_root v y) (J.left_time (refl _)) (J.left_time v)) b)

theorem pass (k : N M) :
    ∃ s, C.P.Pass C.f C.g (J.choices k) k (J.last k) s := by
  let D := J.board k
  obtain ⟨l,hl⟩ := finite_bound D.lenPC.1 (S (J.last k))
  obtain ⟨m,hm⟩ := finite_bound D.dPC.1 (S (J.last k))
  let s := S (J.choices k + J.last k + (l+m))
  have h : l+m ≤ s := ll (leQ _ _) (le_of_lt (IU823FO.next _))
  refine ⟨s,ltS.mpr (ll (leP _ _) (leP _ _)),ltS.mpr (ll (leQ _ _) (leP _ _)),J.canonical k,
    fun i v => ?_⟩
  have r := ltS.mp v
  simp only [Engine.Good,J.points (refl k)]
  refine ⟨ll (hl _ v) (ll (leP _ _) h),ll (hm _ v) (ll (leQ _ _) h),J.within r,J.shape r,
    fun b z => ?_⟩
  exact le_of_lt (((J.known r).2.2.2.2.2 b z).2.1)

theorem issued (J : Journal C (join w X) e) (cfg : Effective C.P w e)
    (eq : C.g = lists C.P.descriptions X) (s n) (l : n ≤ s) :
    Copies C.f C.g (C.P.answers X s) (C.P.supports X s) n := by
  constructor
  · intro i
    rw [←full_pair i]
    intro h r
    have y := guarded J.crossed (lo i) (hi i)
    exact ((probe_spec (cfg.first X s (lo i) (hi i))).2 _ (y.2 (y.1.mp h)) (ll r l)).symm
  intro t h a b
  rw [eq]
  exact full_same cfg.table ((agreeCyl (sample_mem (Cyl X s))).mono (ll h l)) a b
end Journal
end Schedule.Replay
end MartinLR.Grid
