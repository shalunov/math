import RR.ModelPricesNative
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

variable {X Y : Γ → Real M → Real M} {W : Γ → Real M} {I J : Γ → N M}

theorem gap_iff (F H : Real M → Real M) (b d : N M) :
    Discrepancy F H b d ↔ ∀ U : Real M, Inc (OpenAt U 0) →
      Price (fun x => OpenAt U 0 (F x)) (fun x => OpenAt U 0 (H x)) b d := by
  constructor
  · intro h U z
    exact h _ (openR _ _) z (openO _ _)
  intro h Z v z o
  obtain ⟨U,t⟩ := solo_open v o
  have e : Z = OpenAt U 0 := funext fun x => propext (t x).symm
  rw [e] at z ⊢
  exact h U z

theorem open_incD (c : RV A W) : D A (fun z => Inc (OpenAt (W z) 0)) := by
  apply allR
  apply allR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  apply D.imp
  · apply D.allN
    let k := Num.norm (V.last A.up.up)
    exact ((bitD x.up k).eq (Num.const _)).imp ((bitD y.up k).eq (Num.const _))
  exact (openD c.up.up (Num.const _) x).imp (openD c.up.up (Num.const _) y)

theorem gapD (u : Tracks A X) (v : Tracks A Y) (b : Num A I) (d : Num A J) :
    D A (fun z => Discrepancy (X z) (Y z) (I z) (J z)) := by
  simp only [gap_iff]
  apply allR
  let c := RV.view (V.last A)
  exact (open_incD c).imp (priceD (Tracks.up u) (Tracks.up v) c b.up d.up)

theorem exact_price (x : Real M) (b : N M) :
    Discrepancy (fun _ => x) (fun _ => x) b 0 := by
  intro Z d _ _ k
  let H := fun _ : Real M => Z x
  have u : Region M H := fun _ => d (RV.const _)
  have v : Local 0 H := fun _ _ _ => id
  exact ⟨0,H,H,u,v,u,v,empty_price (fun _ h => h.2 h.1) _,
    empty_price (fun _ h => h.2 h.1) _,leP _ _⟩

theorem unit_price (X Y : Real M → Real M) : Discrepancy X Y 0 1 := by
  intro Z _ _ _ k
  let H := fun _ : Real M => False
  have u : Region M H := fun _ => D.no _
  have v : Local 0 H := fun _ _ _ => id
  refine ⟨0,Reading.universeSet,H,Reading.univR M,Reading.univL _,u,v,
    empty_price (fun _ h => h.2 trivial) _,empty_price (fun _ h => h.1) _,?_⟩
  rw [Debit,whole,zp,stretch_zero,pow,stretch_zero]
  exact ll (.inr (next _)) (leQ _ _)

def Distance (X Y : Real M → Real M) (b d : N M) :=
  Discrepancy X Y b d ∧ Discrepancy Y X b d

theorem distanceD (u : Tracks A X) (v : Tracks A Y) (b : Num A I) (d : Num A J) :
    D A (fun z => Distance (X z) (Y z) (I z) (J z)) :=
  (gapD u v b d).and (gapD v u b d)

end Shift
end Lottery
end Listing
end RR.Internal
