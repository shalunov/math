import MartinLR.TimePrice
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Time
open Classical Computes
open MartinLR.Hyp (Full)
open FirstJump.Majorants.Internal
open FirstJump.Majorants.Internal.L2 (list)
open FirstJump.Internal.Shifted (tables AE)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution MartinLR.Rates
open MartinLR.Recovery.Hidden
open FirstJump.Coding.Internal
open Rounding
open RR.Internal.Listing.Lottery.Grid (digit digit_get digitD draw_design)
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M}
variable {a b c d e i j n q g w k l p h L B d' k' : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K I₁ I₂ I₃ I₄ I₅ : Γ → N M}
variable {f u₀ t₀ : Fn M} {K₀ : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
variable {G V : Real M → N M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5800
variable {a' b' : N M}

open MartinLR.Signed (pad schedule orderGrid pad_def)
open MartinLR.Tables (sizeAt rateAt)
open MartinLR.Tables (entry)
variable {o : N M} {G₀ : Real M → N M}
open Signed (frozen depth order_def order_majorant)
open Weighted (Ordering)
open MartinLR.Recovery.Signed (offset_in offset_sum)

variable {a₁ a₂ b₁ b₂ t₁ t₂ f₁ f₂ : N M}

def Cross (a i b j t : N M) :=
  stretch (distance (stretch a j) (stretch b i)) t ≤ pow (plus i j)

theorem cross_sym (u : Cross a i b j k) : Cross b j a i k := by
  rw [Cross,distance_symm,comm j i];exact u

theorem normalize (v : plus i a₁ = n) (w : plus j b₁ = n)
    (h : stretch (distance (stretch a a₁) (stretch b b₁)) k ≤ pow n) :
    Cross a i b j k := by
  have f : plus a₁ (plus i j) = plus j n := by rw [←v,←add_assoc,comm a₁,comm _ j]
  have g : plus b₁ (plus i j) = plus i n := by rw [←w,comm i j,←add_assoc,comm b₁,comm _ i]
  apply cancel_stretch (n:=n)
  have z := stretch_mono (plus i j) h
  rw [stretch_swap _ k,stretch_dist,←stretch_assoc a,←stretch_assoc b,f,g,
    stretch_assoc a,stretch_assoc b,←stretch_dist,stretch_swap _ n,pow,stretch_swap 1 n] at z
  exact z

theorem enlarge (e : Cross a i b j k) (l : N M) :
    stretch (distance (stretch a (plus j l)) (stretch b (plus i l))) k ≤
      pow (plus (plus i j) l) := by
  rw [stretch_assoc a,stretch_assoc b,←stretch_dist,stretch_swap,pow,stretch_assoc 1 (plus i j)]
  exact stretch_mono _ e

theorem cross_triangle (u : Cross a i b j (S k)) (v : Cross b j c l (S k)) :
    Cross a i c l k := by
  have y := enlarge u l
  have z := enlarge v i
  rw [comm l i,comm j i,add_assoc j l,comm l i,←add_assoc,comm j i] at z
  rw [stretch_s] at y z
  have q := chain_error (refl (distance (stretch b (plus i l))
    (stretch c (plus i j)))) (refl (distance (stretch a (plus j l)) (stretch b (plus i l))))
  have p := stretch_mono k q
  rw [stretch_add] at p
  apply cancel_stretch (n:=j)
  rw [stretch_swap,stretch_dist,←stretch_assoc a,←stretch_assoc c,comm l j,pow,←stretch_assoc,
    add_assoc i l,comm l j,←add_assoc]
  apply ll p
  apply cancel_stretch (n:=S 0)
  rw [stretch_add,stretch_s,stretch_zero,stretch_s,stretch_zero,stretch_s,stretch_zero]
  exact sum_mono z y

theorem score_units (h : Data F v₀ E i u β Δ) (s : d ≤ L)
    (e n l g q : N M) (x m r : Real M) :
    let f := schedule (orderGrid Δ)
    let p := depthAt f L q l
    ∃ v, plus (rateAt f d q l) v = units q p ∧
      score Δ e n l g q p x m r d = stretch (Tables.entry Δ f x m e n d q l r g) v := by
  let f := schedule (orderGrid Δ)
  let p := depthAt f L q l
  have a : Clock f := clock (pad_def (order_def h))
  have y : l ≤ p := ll (leQ ..) (ll (leQ ..) (leQ ..))
  have z := depth_at a s q l
  have t : sizeAt f d q l ≤ span p := sum_mono (ll y (leP ..)) z
  obtain ⟨w,W⟩ := apart t
  have A : Measured (frozen Δ f x m e n d q q g) := Energy.Scalar.row (Signed.frozenD h a x m e n d q q) g
  have H : Window (sizeAt f d q l) (frozen Δ f x m e n d q q g) :=
    Signed.frozen_window a (leQ ..) _ _
  have t₀ := Rates.rescale A w H (leP l (depth f d q)) r
  rw [←W] at t₀
  refine ⟨plus w p,?_,?_⟩
  · change plus (rateAt f d q l) (plus w p) = units q p
    rw [rateAt,units,W,add_assoc,add_assoc,add_assoc]
  change score Δ e n l g q p x m r d = _
  rw [score,t₀,stretch_assoc]
  rfl

end MartinLR.Time
