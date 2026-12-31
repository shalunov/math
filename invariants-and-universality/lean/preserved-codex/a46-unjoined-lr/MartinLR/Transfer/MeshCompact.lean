import MartinLR.Transfer.MeshLocal

/-! Diagonal compactness with three binary arrays. The number of
bits needed at each stage is a model function of the stage. -/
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


theorem diagonal {P : N M → Real M → Prop} {a : Fn M}
    (d : ChoiceDef M P) (r : Inside a) (l : ∀ k, Local (a k) (P k))
    (q : ∀ k m, k≤m → ∀ R, P m R → P k R)
    (s : ∀ k, ∃ R, P k R) : ∃ R, ∀ k, P k R := by
  let T := fun j R => ∀ k, k≤j → a k≤j → P k R
  have e : ChoiceDef M T := by
    intro Γ A I Z j y
    let k := Num.norm (V.last A)
    exact D.allN ((k.le j.up).imp ((((FnV.fixed r).call k).le j.up).imp (d k y.up)))
  have u : ∀ j, Local j (T j) :=
    fun _ _ _ g p i m v => l i _ _ (g.mono v) (p i m v)
  have v : ∀ i j, i≤j → ∀ R, T j R → T i R :=
    fun _ _ p _ t k h l => t k (ll h p) (ll l p)
  have b (j) : ∃ R, T j R := by
    obtain ⟨R,p⟩ := s j
    exact ⟨R,fun k l _ => q _ _ l _ p⟩
  obtain ⟨R,c⟩ := Steps.compact e u v b
  exact ⟨R,fun k => c (plus k (a k)) k (leP _ _) (leQ _ _)⟩

def Three (M : Model.{u}) := N M → Real M → Real M → Real M → Prop

def ThreeD (P : Three M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I : Γ → N M} {X Y Z : Γ → Real M},
    Num A I → RV A X → RV A Y → RV A Z →
      D A (fun w => P (I w) (X w) (Y w) (Z w))

def Local3 (P : Three M) (k b : N M) :=
  ∀ a x y a' x' y', Agree a a' b → Agree x x' b → Agree y y' b →
    P k a x y → P k a' x' y'

theorem compact3 {P : Three M} (a : ThreeD P)
    (l : ∀ k, Local3 P k (cp h (n+k)))
    (q : ∀ k m, k≤m → ∀ R B C, P m R B C → P k R B C)
    (s : ∀ k, ∃ R B C, P k R B C) : ∃ R B C, ∀ k, P k R B C := by
  let T := fun k r => P k (evenPart r) (evenPart (oddPart r)) (oddPart (oddPart r))
  let b := fun k => ev (ev (cp h (n+k)))
  have d : ChoiceDef M T := fun k r => a k (evenD r) (evenD (oddD r)) (oddD (oddD r))
  have u : Inside b := by
    let i := (Num.const h).cp ((Num.const n).add (Num.norm (V.root M)))
    exact graph_exists ((i.add i).add (i.add i))
  have t : ∀ k, Local (b k) (T k) := by
    intro k r w v
    obtain ⟨a,c⟩ := split_agree v
    obtain ⟨j,f⟩ := split_agree c
    exact l k _ _ _ _ _ _ (a.mono (leP _ _)) j f
  have r (k) : ∃ R, T k R := by
    obtain ⟨R,B,C,v⟩ := s k
    refine ⟨join R (join B C),?_⟩
    simpa only [T,even_join,odd_join] using v
  obtain ⟨R,w⟩ := diagonal d u t (fun _ _ l _ => q _ _ l _ _ _) r
  exact ⟨_,_,_,w⟩

theorem radius (h n k : N M) : cp h n≤cp h (n+k) := by
  rcases leP n k with a|a
  · rw [plus_eq] at a
    rw [←a]; exact refl _
  exact le_of_lt (cp_lt (strictR _ a))

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
