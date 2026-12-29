import RR.ModelMixTransfer
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

open Reading Path
variable {B V₀ a₀ : Real M} {b d h C w l : N M} {I K : Γ → N M} {X Z : Γ → Real M}

def trackBit (r : Rays M) (w n i : N M) :=
  iter i (fun j y => r.f (look w j) y) n

theorem trackStep (r : Rays M) (w : N M) : Step (fun j y => r.f (look w j) y) :=
  fun j y => r.defn ((Num.const _).look j) y

theorem trackD (r : Rays M) (w : N M) (n : Num A I) (i : Num A K) :
    Num A (fun z => trackBit r w (I z) (K z)) :=
  Num.iter (s:=fun _ j y => r.f (look w j) y) i n
    (r.defn ((Num.const _).look (Num.norm (V.last A)).up) (Num.norm (V.last _)))

theorem trackPC {b : Fn M} (r : Rays M) (u : Computes (Null M) a) (v : Computes (Null M) f)
    (t : Computes (Null M) b) :
    Computes (Null M) (fun i => trackBit r (a i) (f i) (b i)) :=
  loop (s:=fun i j y => r.f (look (a i) j) y) v t
    (r.pc ((u.ap ident.left).look ident.right.left) ident.right.right)

theorem trackS (r : Rays M) (w n i : N M) :
    trackBit r w (S n) i = r.f (look w n) (trackBit r w n i) :=
  iter_succ _ (trackStep r w) _

theorem track_read (r : Rays M) (w n i : N M) (x : Real M) :
    bit (Path.act r.act w n x) (trackBit r w n i) = bit x i := by
  apply D.ind (r:=fun j => bit (Path.act r.act w j x) (trackBit r w j i) = bit x i) _ _ _ n
  · let j := Num.norm (V.root M)
    exact (bitD (actD r.actD (Num.const _) j (RV.const _))
      (trackD r w j (Num.const _))).eq (Num.const _)
  · rw [act0 r.actD,trackBit,iter_zero _ (trackStep _ _)]
  intro j e
  rw [actS r.actD,trackS,r.rule,r.inv,e]

theorem track_onto (r : Rays M) (w n j : N M) : ∃ i, trackBit r w n i = j := by
  apply D.ind (r:=fun n => ∀ j, ∃ i, trackBit r w n i = j) _ _ _ n j
  · apply D.allN
    apply D.exN
    exact (trackD r w (Num.norm (V.root M)).up.up (Num.norm (V.last _))).eq
      (Num.norm (V.last (base M))).up
  · intro j
    exact ⟨j,iter_zero _ (trackStep _ _)⟩
  intro k h j
  obtain ⟨i,l⟩ := h (r.f (look w k) j)
  exact ⟨i,by rw [trackS,l,r.inv]⟩

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
