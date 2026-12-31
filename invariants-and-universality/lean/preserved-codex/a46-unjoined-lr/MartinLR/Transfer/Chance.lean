import MartinLR.Transfer.Exposure
import MartinLR.Transfer.Rates

/-! A fresh packed rank and fresh output block give the required
conditional chance, including when the parent is absent. -/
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

def matched (h n d : N M) (g : Fn M) (θ : N M) (side : Prop) (k j w : N M) :=
  ∃ r, r<count (n+k) h ∧ w=j*count (n+k) h+r ∧ PaidAt h n d g θ side k r

theorem chance (e : LocalPred M P) (q : LocalPred M Q) (a : Inside g)
    (p : 2≤d) (s : Prop) (v : Valid h n g θ) (t : j<m)
    (z : Free P l (m*count (n+k) h) read put)
    (c : ∀ y, y<l → P y → matched h n d g θ s k j (read y) → Q y) :
    tally P l≤4*m*d*tally (fun y => P y ∧ Q y) l := by
  let N := count (n+k) h
  let T := PaidAt h n d g θ s k
  have b : Inside (fun i => j*N+i) :=
    graph_exists ((Num.const _).add (Num.norm (V.root M)))
  have u : tally T N*tally P l≤m*N*tally (fun y => P y ∧ Q y) l := by
    apply inject_count e q (paidD _ _ _ _ _ _ a) z b
    · exact fun _ t' _ => index_lt t t'
    · exact fun _ _ _ _ _ _ => cancel
    intro i y w l d' g'
    have r := index_lt t w
    have h := z.closed _ _ r l g'
    exact c _ h.2 h.1 ⟨i,w,z.written _ _ r l g',d'⟩
  have x := ll (mul_rle (price a p s v k) (tally P l))
    (ll (.inl (show 4*d*tally T N*tally P l=4*d*(tally T N*tally P l) by grind))
      (mul_lle _ u))
  apply dropL (count_pos (n+k) h)
  exact ll x (.inl (by unfold N; grind))

def Exposed (P : N M → Prop) (l m d : N M) (Q : N M → Prop) :=
  (∀ y, y<l → P y → Q y) ∨
    ∃ h n k g θ s j read put, Inside g ∧ Valid h n g θ ∧ j<m ∧
      Free P l (m*count (n+k) h) read put ∧
      ∀ y, y<l → P y → (Q y ↔ matched h n d g θ s k j (read y))

theorem chance_all (e : LocalPred M P) (q : LocalPred M Q)
    (p : 2≤d) (r : 0<m) (c : Exposed P l m d Q) :
    tally P l≤4*m*d*tally (fun y => P y ∧ Q y) l := by
  rcases c with c|⟨h,n,k,g,θ,s,j,read,put,t,v,w,b,f⟩
  · have x := tally_mono (n:=l) e (V:=fun y => P y ∧ Q y)
      (fun i => (e i).and (q i)) (fun i k u => ⟨u,c i k u⟩)
    have y : 0<4*m*d := mul_pos (mul_pos (ltS.mpr (zle _)) r) (tll one_pos
      (ll (le_of_lt (IU823FO.next _)) p))
    apply ll x
    apply ll _ (mul_rle (one_le_of_pos y) _)
    exact .inl (by grind)
  exact chance e q t p s v w b (fun y l r => (f y l r).mpr)

end Trial
end Mesh
end Kernel
end CDF
end MartinLR.Transfer
