import MartinLR.Transfer.Extensions
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 110000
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

namespace Chunks
variable {I U' V' L' H' B' : Γ → N M} {R' : Γ → Real M} {b₀ u₀ r₀ : N M}

theorem dominates (k c j : N M) (l : n ≤ lengthAt J O k j) (T D : Real M) :
    wordMass J O k (cutOf c) j (Cyl D (lengthAt J O k j)) T ≤
      prefixMass J O k c n j (Cyl D n) T := by
  have p : LocalPred M (Cut.mask C.K (cutOf c)) := Cut.maskD C.K (cutOf c)
  unfold wordMass prefixMass Schedule.score
  apply mass_mono (coins J O k)
  · exact (fun r => Grid.bitD (O.clopen.hitD _ (Num.const _) (fillD p (RV.const _) r)))
  · exact (fun r => Grid.bitD (acceptD O (Num.const _) (Num.const _) (Num.const _)
      (fillD p (RV.const _) r)))
  intro X
  dsimp only [Grid.bit]
  split
  · rename_i h
    rw [ite_eq_left (accepts O h l)]
    exact refl _
  exact zle _

def avg (k c q n i w : N M) (T : Real M) :=
  sigma (J.last k) (fun j => portion J k c q i j * prefixMass J O k c n j w T)

theorem avgD (k c q : N M) (n : Num A L') (i : Num A I) (w : Num A U') (r : RV A R') :
    Num A (fun z => avg J O k c q (L' z) (I z) (U' z) (R' z)) := by
  let j := Num.norm (V.last A)
  exact sigmaD (F:=fun z j => portion J k c q (I z) j *
    prefixMass J O k c (L' z) j (U' z) (R' z)) (Num.const _)
    (timesD (portionD J k c q i.up j) (prefixD J O k c j n.up w.up r.up))

theorem avg_cap (H : Catalogue w) (u : TLe (join w X) Y) (a' : TLe A₀ Y)
    (y : C.o=IU823FO.bit Y) (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c))
    (n i m : N M) (T : Real M) :
    let O := J.observer H u a' y
    sigma m (fun w => avg J O k c (lo x) n i w T) ≤
      R J k c (lo x)*((plan c (lo x)).H*Q J O k) := by
  intro O
  let P := portion J k c (lo x) i
  let V := fun j w => prefixMass J O k c n j w T
  let F := fun j w => P j*V j w
  have b : Inside P := graph_exists (portionD J k c _ (Num.const _) (Num.norm (IU823FO.V.root M)))
  have d : Block.Table V := fun j w => prefixD J O k c j (Num.const _) w (RV.const _)
  have r : Block.Table F := fun j w => timesD ((FnV.fixed b).call j) (d j w)
  refine ll (.inl (Block.exchange (Block.Table.flip r) m (J.last k))) ?_
  apply ll _ (mul_rle (amount_part J v l i) _)
  rw [←sum_rmul b]
  apply sigma_mono (Block.Table.sums r _) (fnProd b (inside_const _))
  intro j h
  have z := prefix_cap J O k c n j m T
  have e : O.clopen.h ((J.board k).idAt j)=Walk.height c := by
    change S (3*O.a _)=_
    rw [(J.header_values u a' y H (le_of_lt h)).2.2.1]
    exact v.2.1.1.symm
  rw [e] at z
  exact ll (.inl (sum_lmul (P j) (Block.Table.row d j) _)) (mul_lle _ z)

theorem avg_dominates (b : ∀ j, j<J.last k → portion J k c q i j ≠ 0 → n ≤ lengthAt J O k j)
    (T D : Real M) (a : Fn M) :
    erased J O a D T k c q i ≤ avg J O k c q n i (Cyl D n) T := by
  apply ll (erased_le J O _ _ _ _ _ _ _) _
  let j := Num.norm (IU823FO.V.root M)
  have h : Inside (fun j => portion J k c q i j * prefixMass J O k c n j (Cyl D n) T) :=
    graph_exists (timesD (portionD J k c q (Num.const i) j)
      (prefixD J O k c j (Num.const n) (Num.const (Cyl D n)) (RV.const T)))
  apply sigma_mono (termIn J O D T k c q i (cutOf c)) h
  intro j h
  by_cases p : portion J k c q i j=0
  · rw [p,show ∀ x : N M, 0*x=0 by intros;grind]
    exact zle _
  exact mul_lle _ (dominates J O k c j (b j h p) T D)

end Chunks
end Visits
end MartinLR.Transfer
