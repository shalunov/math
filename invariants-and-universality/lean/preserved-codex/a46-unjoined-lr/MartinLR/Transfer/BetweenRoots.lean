import MartinLR.Transfer.Barrier

/-! Both recorded support and reserved addresses persist between
visits, including through the completion of any number of roots. -/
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


variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

theorem chain_kept (a : Kept r x y) (b : Kept r y z) : Kept r x z :=
  ⟨b.1 ∘ a.1,b.2 ∘ a.2⟩

theorem beginning (k r : N M) : Kept r (J.states k) (data (atRoot J k)) := by
  rw [atRoot,visited,Board.initial]
  simp only [Kept,saved,recorded,prepare,ledger,support,hi_cp,lo_cp,Journal.board,imp_self,and_self]

theorem root_kept (v : AtCall J k c x t) (r : N M) : Kept r (J.states k) x := by
  obtain ⟨n,p⟩ := v.1
  have w := keep C (atRoot J k) r n
  rw [p,visited] at w
  exact chain_kept (beginning J k r) w

theorem completed (v : AtCall J k c x t) (r : N M) : Kept r x (J.states (S k)) := by
  have a : C.O.Reaches (atRoot J k) (done (J.output k) 0) := J.runs _ _
  have d : counter (visit c x t)<counter (done (J.output k) 0) := by
    rw [visit_count,done_count]
    have b := (call_bound J v).2
    rwa [J.next,finish,lo_cp] at b
  have y := monotone C v.1 a d r
  rw [visited,finished] at y
  apply chain_kept y
  rw [J.next]
  exact ⟨fun h => (reserved _ _ _).mpr (.inl h),by simp only [recorded,support,finish,hi_cp,imp_self]⟩

theorem persist (p : i≤j) (r : N M) : Kept r (J.states i) (J.states j) := by
  obtain ⟨d,rfl⟩ := apart p
  apply IU823FO.D.ind (r:=fun z => Kept r (J.states i) (J.states (plus i z))) _ _ _ d
  · let a := (FnV.fixed J.statesPC.1).call ((Num.const i).add (Num.norm (V.root M)))
    exact ((containsD (Num.const _) (Num.const r)).imp (containsD a.hi.lo (Num.const r))).and
      ((containsD (Num.const _) (Num.const r)).imp (containsD a.hi.hi.lo (Num.const r)))
  · rw [p0];exact unchanged _ rfl
  intro k g
  rw [ps]
  exact chain_kept g (chain_kept (root_kept J (root_call J _) _) (completed J (root_call J _) _))

theorem reserved_root (h : AtCall J k c x t) (b : r<k) : saved r x := by
  apply (root_kept J h r).1
  apply (persist J (Sle.mpr b) r).1
  rw [J.next]
  exact (reserved _ _ _).mpr (.inr rfl)

theorem irreversible {k' c' : N M} (h : AtCall J k c x t) (d : AtCall J k' c' y u)
    (l : lo x≤lo y) (r : N M) : Kept r x y := by
  rcases total k k' with (rfl | b)|b
  · rcases l with g|g
    · obtain ⟨j,w⟩ := h.1
      obtain ⟨j',w'⟩ := d.1
      have m : config J (lo x)=visit c x t := (config_at J (asVisit J w)).trans w
      rw [g,config_at J (asVisit J w')] at m
      have v : y=x := by
        have a := congrArg dataAt (show visit c' y u=visit c x t from w'.symm.trans m)
        simpa only [dataAt,visit,hi_cp,lo_cp] using a
      rw [v];exact unchanged _ rfl
    have p := monotone C h.1 d.1 (by rw [visit_count,visit_count];exact g) r
    rwa [visited,visited] at p
  · exact chain_kept (completed J h _) (chain_kept (persist J (Sle.mpr b) _) (root_kept J d _))
  obtain ⟨_,w⟩ := h.1
  obtain ⟨_,w'⟩ := d.1
  exact (nlt l ((asVisit J w').before (asVisit J w) b)).elim

end Book
end Visits
end MartinLR.Transfer
