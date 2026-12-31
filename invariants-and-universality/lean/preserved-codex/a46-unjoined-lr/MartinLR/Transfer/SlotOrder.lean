import MartinLR.Transfer.SlotProgram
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

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}

theorem earlier (a : ActionAt J O T m q j l z i)
    (b : ActionAt J O T n q' j' l' z' i') (h : m<n) :
    base J q l z<base J q' l' z' ∨ q=q' ∧ j=j' ∧ l=l' ∧ z=z' ∧ i<i' := by
  rw [←a.2.2,←b.2.2,pos,pos] at h
  rcases total (base J q l z) (base J q' l' z') with (e|e)|e
  · obtain ⟨_,_,d,_,r,s,t⟩ := same_marker J O a.1.2 b.1.2 e
    refine .inr ⟨(from_args J a.1.1).1.symm.trans ((congrArg lo d).trans (from_args J b.1.1).1),
      r,s,t,?_⟩
    rw [e] at h
    exact (total i' i).resolve_left (fun v => ir _ (llt (monoR _ v) h))
  · exact .inl e
  exact (ir _ (IU823FO.trans h (advance J e (allocate J O b.1 (le_of_lt b.2.1)) _))).elim

include eq in
theorem ordered (f : Fn M) (T : Real M) : Ordered (program J O f T) := by
  intro m n r s t
  obtain ⟨q,j,l,z,i,a⟩ := (active J O _).mp s
  obtain ⟨q',j',l',z',i',b⟩ := (active J O _).mp t
  rw [action_eq J O a,action_eq J O b]
  rcases earlier J O a b r with h|⟨rfl,rfl,rfl,rfl,d⟩
  · exact between J O eq a.1.2 b.1.2 h (bound J O a) (bound J O b) _ _
  exact within J O eq a.1.2 d (bound J O b) _ _

def stop (r : N M) := start J (lo (J.states (S r)))

theorem stopPC : Computes C.o (stop J) :=
  (startPC J).ap (J.statesPC.left.ap ident.succ)

theorem reserved (a : ActionAt J O T m q j l z i)
    (h : (program J O f T m).touched r) : m<stop J r := by
  rw [action_eq J O a] at h
  have k := deadline J O a.1.2 h
  have w := (branch_ok J a.1.2.visit a.1.2.lim _ (active_index J a.1.2.ready 1)).2
  have b : base J q l z<lo (J.states (S r)) := tll (call_bound J w).2
    (Cut.growing (f:=fun i => lo (J.states i)) J.statesPC.left.1
      (fun x _ => le_of_lt (llt (J.start_grade x) (J.ends_grade x))) (refl _) (monoS k))
  have d := advance J b (allocate J O a.1 (le_of_lt a.2.1)) 0
  rw [←a.2.2]
  rw [number,number,show start J (lo (J.states (S r)))+0=start J (lo (J.states (S r))) by grind] at d
  exact d

def useRow (n : N M) := cp 0 (beginAt J O (S n))

include eq in
theorem stable_program (f : Fn M) :
    Stable C.K (Allocation.scale J) (program J (J.observer B v v' y') f) := by
  let O := J.observer B v v' y'
  refine ⟨sound J v v' y' eq f,?_,fun _ _ => local_rule J O,?_⟩
  · intro T n
    refine ⟨useRow J O n,fun U e m h => (read_row J O y' f (n:=n) ?_ h).symm⟩
    exact lane_agree 0 (refl _) e
  intro r
  refine ⟨stop J r,fun T m b h => ?_⟩
  obtain ⟨_,_,_,_,_,w⟩ := (active J O _).mp h.1
  exact ir _ (llt b (reserved J O w h.2))

end Slots
end Book
end Visits
end MartinLR.Transfer
