import MartinLR.Transfer.GlobalCost

/-! The actual rule of a trial in a retained interval, at a sampled
rank and spacing fixed on row zero. -/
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

def priorArea (a : Fn M) (k c q l z s i r : N M) :=
  Used J k c q (endTrial c q l z s i) r ∧ Cut.below C.K (trialCut C a c q l z s i) r

def action (k c x t l z s i r u : N M) : Register.Move M :=
  let q := lo x
  let a := branch J k c x t
  let h := pick J O k c q l z s i r
  ⟨True,q,span J O.width k,slice J a k c q l z s i,priorArea J a k c q l z s i,
    fun T => function J O a k c q l z s i (h T) T,
    fun T => choice J O a k c q l z s i (h T) T,u⟩

theorem accepted (v₀ : AtCall J k c x t) (l z s i r u : N M) (R T : Real M) :
    Register.Move.Accept C.K (Allocation.scale J) (action J O k c x t l z s i r u) R T ↔
    stepMap J O (branch J k c x t) k c (lo x) l z s i (pick J O k c (lo x) l z s i r T)
      (u=1) R T := by
  unfold Register.Move.Accept
  simp only [action,Allocation.scale,node_id J v₀]
  rfl

theorem past_bits (a : Fn M)
    (w : ∀ r, priorArea J a k c q l z s i r → lane r T=lane r T') :
    PriorBits J a k c q l z s i T T' := by
  intro r h b
  have d := congrArg (fun X => IU823FO.bit X (hi r)) (w _ ⟨h,b⟩)
  rwa [lane_bit,lane_bit,full_pair] at d

theorem local_params (k c x t l z s i r u : N M) :
    Register.Sequence.LocalParams (action J O k c x t l z s i r u) := by
  intro T
  refine ⟨span J O.width k,?_⟩
  intro T' e
  let a := branch J k c x t
  let q := lo x
  have p : pick J O k c q l z s i r T=pick J O k c q l z s i r T' := by
    unfold pick Chunks.valid Chunks.names
    rw [P_eq J O e]
  have f : function J O a k c q l z s i (pick J O k c q l z s i r T) T =
      function J O a k c q l z s i (pick J O k c q l z s i r T') T' := by
    rw [p]
    funext j
    apply output_local J O (branchIn J k c x t)
    intro h b
    rw [Register.put,Register.put,Register.write_bit _ (sliceD J _ _ _ _ _ _ _ _),
      Register.write_bit _ (sliceD J _ _ _ _ _ _ _ _),e h b]
  exact ⟨f,congrArg (Register.Threshold.choose _ _) f⟩

include eq in
theorem regular_action (v₀ : AtCall J k c x t) (lim : Cut.Limit C.K (cutOf c))
    (d : Usable J k c (lo x) l z) (b : Spaced s n (Chunks.offset c (lo x))) (g : i<n)
    (r u : N M) :
    let O := J.observer B v v' y'
    Register.Move.RegularAt C.K (Allocation.scale J) (action J O k c x t l z s i r u) := by
  intro O
  let a := branch J k c x t
  let q := lo x
  have p := branch_ok J v₀ lim
  refine ⟨sliceD J _ _ _ _ _ _ _ _,?_,fun _ => functionIn J O (branchIn J _ _ _ _) _ _ _ _ _ _ _ _ _,
    ?_,fun _ _ h t => band_above J t.1 h.2,?_⟩
  · simp only [action,Allocation.scale,node_id J v₀]; exact delta _ _
  · intro T T' w
    have e := past_bits J a (k:=k) (c:=c) (q:=q) (l:=l) (z:=z) (s:=s) (i:=i) w
    have h := pick_same J v v' y' eq d p lim b g e r
    let j := pick J O k c q l z s i r T
    have f := frozen J v v' y' eq lim (branchIn J _ _ _ _) e j
    have m := choice_frozen J v v' y' eq lim (branchIn J _ _ _ _) e j
    have t : j=pick J O k c q l z s i r T' := h
    exact ⟨f.trans (congrArg (fun u => function J O a k c q l z s i u T') t),
      m.trans (congrArg (fun u => choice J O a k c q l z s i u T') t)⟩
  intro h
  have m : trialMask J a k c q l z s i (cp 0 0) := by
    rw [trialMask,partMask,lo_cp];exact h.1
  exact trial_nonzero J d p lim b g m (lo_cp _ _)

end Book
end Visits
end MartinLR.Transfer
