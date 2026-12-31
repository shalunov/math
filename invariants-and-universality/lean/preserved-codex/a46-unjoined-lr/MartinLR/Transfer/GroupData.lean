import MartinLR.Transfer.PrefixScore
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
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

theorem erased_le (a : Fn M) (D T : Real M) (k c q i : N M) :
    erased J O a D T k c q i ≤ resampled J O D T k c q i (cutOf c) := by
  unfold erased
  split
  · exact zle _
  exact refl _

theorem valid_table (H : Catalogue w) (u : TLe (join w X) Y) (a' : TLe A₀ Y)
    (y : C.o=IU823FO.bit Y) (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c))
    (h : Inside a) (T : Real M) :
    let O := J.observer H u a' y
    (data J O h T k c (lo x)).Valid (plan c (lo x)).layout (plan c (lo x)).H
      (R J k c (lo x)) (Q J O k) := by
  intro O
  refine ⟨fun i _ => amount_part J v l i,?_,?_,?_,?_,?_⟩
  · intro i _ j hj
    have b := word_cap J O k (cutOf c) j (capacity J O k) T
    have e : O.clopen.h ((J.board k).idAt j)=Walk.height c := by
      change S (3*O.a _)=_
      rw [(J.header_values u a' y H (le_of_lt hj)).2.2.1]
      exact v.2.1.1.symm
    rw [e] at b
    exact b
  · intro i _ j hj D
    exact llt (level_le _ _ ⟨D,rfl⟩) (capacity_ok J O hj)
  · intro D i _
    exact ll (erased_le J O _ _ _ _ _ _ _) (cap_sum J O v l _ _ _ _)
  · intro D i _
    exact erased_le J O _ _ _ _ _ _ _
  intro i _ j hj b r p d e z
  exact erased_prefix J O (ordered J H u a' y k) hj b p z T a

theorem ownIn (h : Inside a) (D T : Real M) (k c q : N M) :
    Inside (ownMass J O a D T k c q) := by
  let i := Num.norm (V.root M)
  let u := (FnV.fixed C.run.disp.1).call ((Num.const (cutOf c)).cp
    (((FnV.fixed h).call i).hi.lo.lo.cp ((FnV.fixed h).call i).hi.lo))
  unfold ownMass
  simp only [branchCut]
  exact graph_exists (resampledD J O T k c q (RV.const _) i u.pred.hi.s)

theorem failedIn (h : Inside a) (D T : Real M) (k c q : N M) :
    LocalPred M (fun i => Fails J O D T k (branchAt C c q i (a i))) := by
  intro Γ A I i
  apply ((Num.const (R J k c q * Q J O k)).lt (timesD (Num.const (16*(plan c q).inverse))
    ((FnV.fixed (ownIn J O h D T k c q)).call i))).congr
  intro z
  exact (erased_iff J O _ _ _ _ _ _ _).symm

theorem fullIn (D T : Real M) (k c q : N M) :
    Inside (component J O D T k c q) := by
  have e : component J O D T k c q=fun i => resampled J O D T k c q i (cutOf c) :=
    funext fun i => resampled_eq J O D T k c q i _ _
  rw [e]
  exact graph_exists (resampledD J O T k c q (RV.const _) (Num.norm (V.root M)) (Num.const _))

theorem keep_eq (h : Inside a) (D T : Real M) (k c q : N M) :
    (data J O h T k c q).score D = Limit.keep (component J O D T k c q)
      (fun i => Fails J O D T k (branchAt C c q i (a i))) := by
  funext i
  change erased J O a D T k c q i=_
  unfold erased Limit.keep component
  simp only [erased_iff,resampled_eq]

end Visits
end MartinLR.Transfer
