import Directed.FiberAll
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def readPatch (f : Fn M) (k : N M) (X : Real M) (i : N M) :=
  IU823FO.look (viewAt f (plus k (S i)) 0 X) i
def patch (f : Fn M) (k : N M) (X : Real M) := tape (readPatch f k X)
def scopeAt (f : Fn M) (k j : N M) := plus j (fence f (plus k j))

theorem readPatchD (h : Inside f) (k : Num A p) (u : RV A x) :
    FnV A (fun z => readPatch f (p z) (x z)) :=
  let i := Num.norm (V.last A)
  (viewD h (k.up.add i.s) (Num.const _) u.up).look i

theorem patchD (h : Inside f) : FamilyD M (patch f) :=
  fun i x => (readPatchD h i x).tape

theorem patch_at (h : Inside f) (k : N M) (X : Real M) (i : N M) :
    bit (patch f k X) i = IU823FO.bool (readPatch f k X i) :=
  ((readPatchD h (Num.const (A:=base M) k) (RV.const X)).internal M.empty).bit_tape i

theorem patch_frame (h : Inside f) (k : N M) : Frame (patch f k) (scopeAt f k) := by
  refine ⟨fun x => patchD h (Num.const _) x,?_,fun _ => leP _ _,?_⟩
  · let i := Num.norm (V.root M)
    exact graph_exists (i.add (fenceD h ((Num.const _).add i)))
  intro j X Y e i v
  have w : lo (f (plus k (S i))) ≤ scopeAt f k j :=
    ll (lo_le _) (ll (guarded h (sum_mono (refl k) (Sle.mpr v))) (leQ _ _))
  rw [patch_at h,patch_at h,readPatch,readPatch,view_agree (fun _ l => e _ (tll l w))]

theorem patched (ad : AD M) (u : MapD σ) :
    ∃ f, Inside f ∧ AE (fun x => ∃ k, patch f k x = σ x) := by
  let T := fun _ : N M => σ
  have d : FamilyD M T := fun _ x => u x
  let f := Predictor.book T 1
  have h : Inside f := book_in d 1
  refine ⟨f,h,?_⟩
  apply (fits_eventually (T:=T) ad d h (fits_book ad d 1)).mono
  rintro x ⟨k,t⟩
  refine ⟨k,Real.by_bit fun i => ?_⟩
  rw [patch_at h,readPatch,t _ (leP _ _) 0 one_pos,Cyl,
      look_tab (bitIn _) (tll (next _) (leQ _ _)),bit_bool]

end Game

end Observation

end Directed
