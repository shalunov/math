import MartinLR.Transfer.Heights

/-! Integer lengths in the common refinement of two interval tables.
The coupling is symmetric, with the two exact marginals and support
on intersecting cells. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 190000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Overlap
variable {p q a₀ a₁ b₀ b₁ k : N M} {I J K L : Γ → N M}

def cap (u v : N M) := if u ≤ v then u else v

theorem capD (i : Num A I) (j : Num A J) : Num A (fun z => cap (I z) (J z)) :=
  Num.cond (i.le j) i j
theorem small (v : u ≤ x) : cap u x = u := ite_eq_left v
theorem large (v : x ≤ u) : cap u x = x := by
  rcases v with rfl|v
  · exact small (refl _)
  exact ite_eq_right (fun e => nlt e v)
theorem sym (x u : N M) : cap u x = cap x u := by
  rcases total x u with h|h
  · rw [large h,small h]
  rw [large (le_of_lt h),small (le_of_lt h)]

def overlap (a b s t : N M) := IU823FO.cut (cap b t+cap a s) (cap a t+cap b s)
theorem overlapD (i : Num A I) (j : Num A J) (k : Num A K) (l : Num A L) :
    Num A (fun z => overlap (I z) (J z) (K z) (L z)) :=
  ((capD j l).add (capD i k)).cut ((capD i l).add (capD j k))

theorem flip (a b s t : N M) : overlap a b s t = overlap s t a b := by
  rw [overlap,overlap,sym t b,sym s a,sym t a,sym s b,
    show cap t a+cap s b=cap s b+cap t a by grind]

theorem delta (a : a₀ ≤ a₁) (b : b₀ ≤ b₁) :
    cap a₀ b₁+cap a₁ b₀+overlap a₀ a₁ b₀ b₁ = cap a₁ b₁+cap a₀ b₀ := by
  apply restore
  unfold cap
  split <;> split <;> split <;> split <;> grind

theorem active (a : a₀ ≤ a₁) (b : b₀ ≤ b₁) (h : 0 < overlap a₀ a₁ b₀ b₁) :
    a₀ < b₁ ∧ b₀ < a₁ := by
  have z := delta a b
  constructor
  · apply (total _ _).resolve_left
    intro l
    rw [large l,large (ll b (ll l a)),large (ll l a),large (ll b l)] at z
    grind
  apply (total _ _).resolve_left
  intro l
  rw [small (ll a (ll l b)),small l,small (ll l b),small (ll a l)] at z
  grind


def against (a b : N M) (f : Fn M) (i : N M) :=
  overlap a b (sigma i f) (sigma (S i) f)

theorem againstD (a b : N M) (d : Inside f) : Inside (against a b f) := by
  let i := Num.norm (V.root M)
  exact graph_exists (overlapD (Num.const _) (Num.const _)
    (sigmaD i (FnV.fixed d)) (sigmaD i.s (FnV.fixed d)))

theorem telescoping (a : a₀ ≤ a₁) (d : Inside f) (n) :
    sigma n (against a₀ a₁ f)+cap a₀ (sigma n f) = cap a₁ (sigma n f) := by
  have w := againstD a₀ a₁ d
  apply D.ind (r:=fun n => sigma n (against a₀ a₁ f)+cap a₀ (sigma n f) =
    cap a₁ (sigma n f)) _ _ _ n
  · let i := Num.norm (V.root M)
    let s := sigmaD i (FnV.fixed d)
    exact ((sigmaD i (FnV.fixed w)).add (capD (Num.const _) s)).eq (capD (Num.const _) s)
  · rw [sigma0 w,sigma0 d,large (zle _),large (zle _),←plus_eq,zp]
  intro i h
  have r := delta a (prefix_le d (le_of_lt (next i)))
  rw [sigmaS w,plus_eq,against]
  grind

theorem marginal (d : Inside f) (h : x+k ≤ sigma n f) :
    sigma n (against x (x+k) f) = k := by
  have l := leP x k
  have z := telescoping l d n
  rw [plus_eq] at z
  rw [small (ll l h),small h] at z
  grind

def joint (c : N M) (f : Fn M) (i j : N M) :=
  overlap (i*c) (i*c+c) (sigma j f) (sigma (S j) f)

theorem jointD (c : N M) (d : Inside f) : Block.Table (joint c f) :=
  fun i j => overlapD (timesD i (Num.const _))
    ((timesD i (Num.const _)).add (Num.const _)) (sigmaD j (FnV.fixed d))
    (sigmaD j.s (FnV.fixed d))

theorem support (d : Inside f) (h : 0 < joint c f x u) : Cell c f x u := by
  have r := active (leP (x*c) c) (prefix_le d (le_of_lt (next u))) h
  rw [Cell,show (x+1)*c=x*c+c by grind]
  exact ⟨le_of_lt r.2,le_of_lt r.1⟩

theorem row (d : Inside f) (e : sigma n f = n*c) (i : x<n) :
    sigma n (joint c f x) = c := by
  apply marginal d
  rw [e,show x*c+c=(x+1)*c by grind,←succ_add]
  exact mul_rle (Sle.mpr i) _

theorem column (d : Inside f) (e : sigma n f = n*c) (j : u<n) :
    sigma n (fun i => joint c f i u) = f u := by
  have h : sigma u f + f u ≤ sigma n (fun _ => c) := by
    rw [←plus_eq,←sigmaS d,sum_const,←e]
    exact prefix_le d (Sle.mpr j)
  refine Eq.trans (congrArg (sigma n) (funext fun i => ?_)) (marginal (inside_const _) h)
  rw [joint,flip,against,sigmaS d,sigmaS (inside_const _)]
  rfl

end Overlap
end CDF
end MartinLR.Transfer

