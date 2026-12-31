import MartinLR.Transfer.SlotOrder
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

include y'

theorem usePC : Computes C.o (useRow J O) :=
  (kon 0).pair ((beginPC J O y').ap ident.succ)

theorem codeD (m : Num A I) (t : RV A R') :
    Num A (fun r => code J O (R' r) (I r)) := by
  let g := codePC J O y' ident.right ident.left
  have b := (FnV.fixed g.1).call (m.cp (cylD t ((FnV.fixed (usePC J O y').1).call m)))
  have h : (fun r => code J O (R' r) (I r)) =
      (fun r => code J O (sample (hi (cp (I r) (Cyl (R' r) (useRow J O (I r))))))
        (lo (cp (I r) (Cyl (R' r) (useRow J O (I r)))))) := by
    funext r
    rw [lo_cp,hi_cp]
    exact stable J O y' (n:=I r) (lane_agree 0 (refl _) (agreeCyl (sample_mem _))) (refl _)
  rw [h]
  exact b

theorem groupD (f : Fn M) (T : Real M) : Inside (fun m => (program J O f T m).group) := by
  simp only [group_eq]
  exact graph_exists (codeD J O y' (Num.norm (V.root M)) (RV.const T)).lo

theorem actionD (f : Fn M) (T : Real M) :
    LocalPred M (fun m => (program J O f T m).active) := by
  intro Γ A I i
  apply (((codeD J O y' i (RV.const T)).eq (Num.const 0)).neg).congr
  intro r
  exact (active_iff J O).trans (active J O f).symm

def address (T : Real M) (q m : N M) :=
  draw (code J O T m)*lanesAt J q + trial (code J O T m)

theorem addressD (T : Real M) (q : N M) : Inside (address J O T q) :=
  let d := codeD J O y' (Num.norm (V.root M)) (RV.const T)
  graph_exists ((timesD d.hi.lo (Num.const (lanesAt J q))).add d.hi.hi.hi.hi)

omit y' in
theorem recover (h : (program J O f T m).group=q ∧ (program J O f T m).active) :
    ∃ j l z i, ActionAt J O T m q j l z i ∧ address J O T q m=j*lanesAt J q+i := by
  obtain ⟨q',j,l,z,i,p⟩ := (active J O _).mp h.2
  have d := h.1
  rw [group_eq,read J O p,group,tag,lo_cp] at d
  subst q'
  exact ⟨j,l,z,i,p,by simp only [address,read J O p,draw,trial,tag,lo_cp,hi_cp]⟩

theorem capacity (f : Fn M) (T : Real M) (n : N M) :
    Capacity (program J O f T) (Allocation.scale J) n := by
  intro q
  let V := program J O f T
  have h : LocalPred M (fun i => (V i).group=q ∧ (V i).active) :=
    fun i => (((FnV.fixed (groupD J O y' f T)).call i).eq (Num.const q)).and (actionD J O y' f T i)
  apply (tally_card h n).le (card_initial _) (addressD J O y' T q)
  · intro m a
    obtain ⟨j,l,z,i,p,b⟩ := recover J O a.1
    rw [b]
    have r : Rates.samples (Allocation.scale J q)=blocks J q := by simp only [Rates.samples,←Counting.mul_eq,Limit.mul_bridge];rfl
    have s : Rates.countTrials (Allocation.scale J q)=lanesAt J q := by simp only [Rates.countTrials,←Counting.mul_eq,Limit.mul_bridge];rfl
    rw [r,s]
    exact index_lt ((entry_iff J O).mp p.1).2.2.1.2.1 p.2.1
  intro m n a b t
  obtain ⟨j,l,z,i,p,c⟩ := recover J O a.1
  obtain ⟨j',l',z',i',p',c'⟩ := recover J O b.1
  rw [c,c'] at t
  have g := uniqueIndex p.2.1 p'.2.1 t
  subst j'
  have r := cancel t
  subst i'
  obtain ⟨rfl,rfl⟩ := Allocation.unique_pick ((entry_iff J O).mp p.1).2.2.1.2.2
    ((entry_iff J O).mp p'.1).2.2.1.2.2
  exact p.2.2.symm.trans p'.2.2

theorem span_bound (h : (program J O f T m).active) (r : m<n) :
    (program J O f T m).span≤beginAt J O n := by
  obtain ⟨q,j,l,z,i,w⟩ := (active J O _).mp h
  rw [action_eq J O w]
  refine ll (after_observations J O y' w.1.2.visit) ?_
  rw [(from_args J w.1.1).1]
  exact ll (leP _ _) (separated J O y' (IU823FO.trans (before_position J O w) r))

end Slots
end Book
end Visits
end MartinLR.Transfer
