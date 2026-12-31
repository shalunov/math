import MartinLR.Passage.Witness
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 240000
set_option maxRecDepth 650
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {Z r : Real M} {J : Catalog X} {k₀ d₀ : N M}

def rebased (a k t : N M) :=
  IU823FO.tab k (fun g => stretch (look a g) t)

theorem rebaseD (a : Num A i) (p : Num A j) (t : Num A k) :
    Num A (fun z => rebased (i z) (j z) (k z)) :=
  p.tab (r:=fun z g => stretch (look (i z) g) (k z))
    (stretchD (a.up.look (Num.norm (V.last A))) t.up)

theorem rebase_read (a t : N M) (p : x < k₀) :
    look (rebased a k₀ t) x = stretch (look a x) t :=
  look_tab (scale_inside _ (look_in _)) p

theorem rebase_score (a k t n j w : N M) :
    score (look (rebased a k t)) n j k w = stretch (score (look a) n j k w) t := by
  have p := Family.col (entryD (look_in a) n j) w
  have q := Family.col (entryD (look_in (rebased a k t)) n j) w
  unfold score
  rw [←sigma_scale t p]
  apply sigma_eq q (scale_inside t p)
  intro g h
  rw [entry,entry,rebase_read _ _ h,times_shift]

theorem rebase_half (a k d t n j : N M) :
    aboveHalf (look (rebased a k t)) n j k (plus d t) = aboveHalf (look a) n j k d := by
  funext w
  apply propext
  unfold aboveHalf ev
  rw [rebase_score,←stretch_add,pow,stretch_assoc]
  exact and_congr_right fun _ => ⟨fun h => (total _ _).resolve_left fun u =>
    nlt (stretch_mono t u) h,stretch_lt _⟩

theorem rebase_eq (a k d t n j w : N M) :
    candidate (look (rebased a k t)) n j k (plus d t) w ↔
      candidate (look a) n j k d w := by
  unfold candidate smallList
  rw [rebase_half]

def alignAt (J : Catalog X) (Z : Real M) (n d : N M) : Process M := fun l r =>
  let k := keyAt n l r
  rebased (dataRow J Z k) (J.count n) (IU823FO.cut d (J.precision k))

theorem align_scalar (J : Catalog X) (Z : Real M) (n d : N M) :
    Scalar (alignAt J Z n d) := by
  intro Γ A i r l x
  have b := (Num.const n).cp (l.cp (cylD x l))
  have u := (FnV.fixed J.supportPC.1).call b
  have v := (FnV.fixed J.weightsPC.1).call (b.cp (cylD (RV.const Z) u))
  exact rebaseD v (Num.const _) ((Num.const _).cut ((FnV.fixed J.precisionPC.1).call b))

theorem align_window (J : Catalog X) (Z : Real M) (n d l : N M) :
    Window l (alignAt J Z n d l) := by
  intro x y h
  unfold alignAt keyAt
  rw [cyl_eq h]

theorem align_exact (b : J.precision (keyAt n l r) ≤ d₀) (Z : Real M) (i w : N M) :
    clopen J Z n i w l r ↔ lists (alignAt J Z n d₀) n (J.count n) d₀ i w l r := by
  obtain ⟨v,h⟩ := apart b
  unfold lists alignAt
  rw [h]
  dsimp only
  rw [cut_plus]
  exact (rebase_eq _ _ _ _ _ _ _).symm

end MartinLR.Weighted
