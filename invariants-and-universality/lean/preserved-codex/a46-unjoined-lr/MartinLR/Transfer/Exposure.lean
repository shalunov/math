import MartinLR.Transfer.TrialRecord

/-! Condition on a finite output history by overwriting unused coordinates.
The map recording the old value and the rewritten word is injective.
This requires no independence of the successes in different trials. -/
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


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

namespace Trial
variable {d θ j a₀ a₁ a₂ : N M} {R O Y Z B : Real M}

variable {P Q : N M → Prop} {read : Fn M} {put : N M → Fn M}

structure Free (P : N M → Prop) (N₀ m : N M) (read : Fn M) (put : N M → Fn M) : Prop where
  rd : Inside read
  wr : Block.Table put
  range : ∀ y, y<N₀ → P y → read y<m
  closed : ∀ r y, r<m → y<N₀ → P y → P (put r y) ∧ put r y<N₀
  written : ∀ r y, r<m → y<N₀ → P y → read (put r y)=r
  restore : ∀ r y, r<m → y<N₀ → P y → put (read y) (put r y)=y

theorem inject_count {T : N M → Prop} (p : LocalPred M P) (q : LocalPred M Q)
    (z : LocalPred M T) (u : Free P l m read put) (a : Inside f)
    (b : ∀ i, i<n → T i → f i<m)
    (inj : ∀ i j, i<n → j<n → T i → T j → f i=f j → i=j)
    (pay : ∀ i y, i<n → y<l → T i → P y → Q (put (f i) y)) :
    tally T n*tally P l ≤ m*tally (fun y => P y ∧ Q y) l := by
  obtain ⟨g,w⟩ := tally_card z n
  have e := copies_card (Z:=fun i => P i ∧ i<l)
    (fun i => (p i).and (i.lt (Num.const l))) (tally_card p l) (tally T n)
  have c := copies_card (Z:=fun i => (P i ∧ Q i) ∧ i<l)
    (fun i => ((p i).and (q i)).and (i.lt (Num.const l)))
    (tally_card (fun i => (p i).and (q i)) l) m
  let W := fun i => f (val M g i)
  let F := fun t => cp (read (hi t)) (put (W (lo t)) (hi t))
  have d : Inside F := by
    let i := Num.norm (V.root M)
    exact graph_exists (((FnV.fixed u.rd).call i.hi).cp
      (u.wr ((FnV.fixed a).call (Num.val (V.const g) i.lo)) i.hi))
  have t (i) (a : i<tally T n) : W i<m :=
    b _ (w.has a).2 (w.has a).1
  apply e.le c d
  · rintro _ ⟨i,y,v,⟨r,k⟩,rfl⟩
    obtain ⟨h,l⟩ := u.closed _ _ (t _ v) k r
    exact ⟨_,_,u.range _ k r,⟨⟨h,pay _ _ (w.has v).2 k (w.has v).1 r⟩,l⟩,by
      simp only [F,lo_cp,hi_cp]⟩
  rintro _ _ ⟨i,y,v,⟨r,k⟩,rfl⟩ ⟨j,z,b',⟨r',k'⟩,rfl⟩ l'
  simp only [F,lo_cp,hi_cp] at l'
  obtain ⟨x,s⟩ := cp_inj l'
  have y' := u.restore _ _ (t _ v) k r
  rw [x,s,u.restore _ _ (t _ b') k' r'] at y'
  have g' := u.written _ _ (t _ v) k r
  rw [s,u.written _ _ (t _ b') k' r'] at g'
  have m := inj _ _ (w.has b').2 (w.has v).2 (w.has b').1 (w.has v).1 g'
  rw [w.1 _ _ b' v m,y']

end Trial
end Mesh
end Kernel
end CDF
end MartinLR.Transfer
