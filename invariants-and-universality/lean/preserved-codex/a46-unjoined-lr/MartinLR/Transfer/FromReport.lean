import MartinLR.Transfer.Collection
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Reports
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

open IU8114.Finite
variable {e : N M} {T : Real M} {E : Real M → Prop}

open MartinLR.Hyp Pool Hierarchy
open Visits.Book.Slots.Forecast.Numeric
variable {K : Real M} {G : FirstJump.AttainmentInternal.Graph M}
variable {F : Real M → M.obj} {D d u v A₀ : Real M}

namespace Selection
variable {I H J : Γ → N M} {R S T' U' : Γ → Real M} {W : Γ → Fn M}
variable {h : Full K} {z₀ : Real M} {q : N M} {Y : Real M}

open MartinLR.Grid Schedule Schedule.Replay
def Record (h : Full K) (i : N M) := Collection h (lo i=0) (hi i)

theorem recordD (h : Full K)
    {Γ : Type u} {A : Ctx M Γ} {I : Γ → N M} {R S : Γ → Real M}
    (i : Num A I) (x : RV A R) (y : RV A S) :
    IU823FO.D A (fun t => Record h (I t) (R t) (S t)) := by
  let p := i.lo.eq (Num.const 0)
  apply ((p.and (collectionD h True i.hi x y)).or
    (p.neg.and (collectionD h False i.hi x y))).congr
  intro z
  by_cases b : lo (I z)=0 <;> simp [Record,b]

theorem from_report (ad : AD M) (h : Full K)
    {w : Real M} {C : Course M} (B : Catalogue w) (J : Journal C (join w X) e)
    (y : C.o=IU823FO.bit (join (join w X) u))
    (k : C.K=K) (g : C.g=lists B.rows X)
    (v : TLe K w) (m : Marks.RandomMark (join w X) (joined K) (join u T))
    (b : TLe D Y)
    (p : J.Scheduled K D T (J.observer B (join_l _ _) (join_r _ _) y)) :
    ∃ i, Record h i (join w X) Y := by
  subst K
  let O := J.observer B (join_l _ _) (join_r _ _) y
  obtain ⟨q,t⟩ := tree_index m
  rcases Visits.alternatives J O y p with ⟨e,a,r⟩|l
  · refine ⟨cp 0 (cp q e),?_⟩
    simp only [Record,lo_cp,hi_cp,Collection,Part,ite_true]
    exact ⟨u,T,D,t,m.1,b,Visits.report J O,(Visits.reportPC J O y).1,a,r⟩
  have key : Computes C.o (IU823FO.bit C.K) := by
    rw [y];exact (v.trans (join_l _ _)).trans (join_l _ _)
  have a := Visits.Book.Slots.reportPC J O y key
  rw [y] at a
  obtain ⟨e,c⟩ := Finite.compile a
  refine ⟨cp (S 0) (cp q e),?_⟩
  simp only [Record,lo_cp,hi_cp,Collection,Part,ite_eq_right (sn _)]
  exact ⟨u,T,D,t,m.1,b,_,a.1,c,tested J (join_l _ _) (join_r _ _) y g key,
    scores J (join_l _ _) (join_r _ _) y g key ad (vanLambalgen.mp m.1).2 l⟩
end Selection
end Reports
end MartinLR.Transfer
