import MartinLR.RateSelect
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Rates
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp MartinLR.Signed
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}
open Weighted (aligned keyAt Catalog dataRow)
open FirstJump.Coding.Internal (wordsD stage_local)
variable {I₁ I₂ I₃ I₄ I₅ : Γ → N M}
open FirstJump.Minima.Internal (accessSelf)
open Rounding (distance)
open MartinLR.Tables MartinLR.Recovery.Hidden
open FirstJump.Internal.Shifted (AE)
open RR.Internal.Reading
variable {d' k' L : N M} {T R : Fn M} {I₆ I₇ : Γ → N M}

theorem finite_bound {P : N M → N M → Prop}
    (a : ∀ {Γ : Type u} {C : Ctx M Γ} {I J : Γ → N M},
      Num C I → Num C J → D C (fun z => P (I z) (J z)))
    (s : ∀ i j k, j ≤ k → P i j → P i k) (l : N M)
    (b : ∀ i, i < l → ∃ j, P i j) :
    ∃ j, ∀ i, i < l → P i j := by
  revert b
  apply D.ind (r:=fun l => (∀ i, i < l → ∃ j, P i j) → ∃ j, ∀ i, i < l → P i j) _ _ _ l
  · apply D.imp
    · apply D.allN
      let i := Num.norm (V.last (base M))
      apply D.imp (i.lt (Num.norm (V.root M)).up)
      apply D.exN
      exact a i.up (Num.norm (V.last (base M).up))
    apply D.exN; apply D.allN
    let i := Num.norm (V.last (base M).up)
    exact (i.lt (Num.norm (V.root M)).up.up).imp (a i (Num.norm (V.last (base M))).up)
  · exact fun _ => ⟨0,fun i p => (lt0 i p).elim⟩
  intro n h v
  obtain ⟨q,u⟩ := h fun i t => v i (ltS.mpr (.inr t))
  obtain ⟨k,w⟩ := v n (next _)
  refine ⟨plus q k,fun i t => ?_⟩
  rcases ltS.mp t with rfl|p
  · exact s _ _ _ (leQ _ _) w
  exact s _ _ _ (leP _ _) (u i p)

theorem horizon (h : Data F v₀ E i u β Δ) (a : Clock f)
    (t : Inside T) (b : Inside R)
    (p : ∀ i, AllLater Δ f e m i (T i) (R i)) (n L : N M) :
    ∃ d k, L ≤ d ∧ ∀ l, l ≤ L → ∀ k', k ≤ k' →
      Nearby Δ f e m n l (T (cp n l)) (R (cp n l)) d k' L := by
  obtain ⟨D₀,D₁⟩ := finite_bound (P:=fun l z => T (cp n l) ≤ z)
    (fun l z => ((FnV.fixed t).call ((Num.const n).cp l)).le z)
    (fun _ _ _ q r => ll r q) (S L) (fun _ _ => ⟨_,refl _⟩)
  let d := plus L D₀
  let B := fun l k => ∀ k', k ≤ k' →
    Nearby Δ f e m n l (T (cp n l)) (R (cp n l)) d k' L
  have v (l) (r : l < S L) : ∃ k, B l k := by
    have y := p (cp n l)
    unfold AllLater at y
    rw [lo_cp,hi_cp] at y
    exact y d (ll (D₁ l r) (leQ _ _)) L (ltS.mp r)
  obtain ⟨k,z⟩ := finite_bound (P:=B) (by
    intro Γ C I J l k
    apply D.allN
    let r := Num.norm (V.last C)
    let s := (Num.const n).cp l
    exact (k.up.le r).imp (nearbyD h a e (RV.const _) (Num.const _) l.up
      ((FnV.fixed t).call s).up ((FnV.fixed b).call s).up (Num.const _) r (Num.const _)))
    (fun _ _ _ w z _ c => z _ (ll w c)) (S L) v
  exact ⟨d,k,leP _ _,fun l u => z l (ltS.mpr u)⟩

theorem accurate (h : Data F v₀ E i u β Δ) (a : Clock f)
    (t : Inside T) (b : Inside R) (p : ∀ i, AllLater Δ f e m i (T i) (R i))
    (x : Real M) : Accurate Δ f T R x m e := by
  intro n L
  obtain ⟨d,k,v,r⟩ := horizon h a t b p n L
  let z := plus L k
  refine ⟨d,loss n,z,v,ll (leP _ _) (leQ _ _),le_of_lt (Cubical.depth_large _),
    fun l w _ y => ?_⟩
  have q := r l y (plus (loss n) z) (ll (leQ L k) (leQ _ _))
  exact ⟨q.1,q.2 x w⟩

end MartinLR.Rates
