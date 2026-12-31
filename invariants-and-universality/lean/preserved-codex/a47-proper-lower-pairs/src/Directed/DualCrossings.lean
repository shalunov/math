import Directed.DualSequence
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

def ordered (σ : Real M → Real M) (k : N M) :=
  ∀ X Y m, rank X m < rank Y m → rank (σ X) k ≤ rank (σ Y) k

theorem rank_strict (e : rank X m < rank Y m) (l : m ≤ n) : rank X n < rank Y n := by
  obtain ⟨i,rfl⟩ := apart l
  exact tll (rank_grow _ e i) (Product.rank_lower _ _ _)

theorem rank_order (e : rank X m < rank Y m) (n : N M) : rank X n ≤ rank Y n := by
  apply (total _ _).resolve_right
  intro h
  exact nlt (le_of_lt (rank_strict e (leP m n))) (rank_strict h (leQ m n))

theorem ordered_down (a : ordered σ k) (l : i ≤ k) : ordered σ i := by
  intro x y j z
  exact (total _ _).resolve_right (fun h => nlt (a x y _ z) (rank_strict h l))

theorem allocation_ordered (h : Inside f) (k m : N M) : ordered (allocation k m f) k := by
  intro x y j t
  unfold allocation
  rw [atom_rank (place_spec h _ _).2,atom_rank (place_spec h _ _).2]
  exact place_mono h k (rank_order t m)

def crossAt (σ : Real M → Real M) (k m w i : N M) :=
  ∃ x y, w = Cyl x m ∧ w = Cyl y m ∧ rank (σ x) k = i ∧ i < rank (σ y) k

def crossing (σ : Real M → Real M) (k m : N M) (x : Real M) :=
  ∃ i, crossAt σ k m (Cyl x m) i

theorem crossD (h : MapD σ) (k m : N M) : SeqDef M (crossAt σ k m) := by
  intro Γ A _ _ w i
  apply D.exR
  apply D.exR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  exact (w.up.up.eq (cylD x (Num.const m))).and
    ((w.up.up.eq (cylD y (Num.const _))).and
      (((rankD (h x) (Num.const k)).eq i.up.up).and (i.up.up.lt (rankD (h y) (Num.const _)))))

theorem crossingR (h : MapD σ) (k m : N M) : Region M (crossing σ k m) := by
  intro Γ A _ x
  apply D.exN
  exact crossD h k m (cylD x.up (Num.const _)) (Num.norm (V.last A))

theorem crossingL (σ : Real M → Real M) (k m : N M) : Local m (crossing σ k m) := by
  intro x y q
  unfold crossing
  rw [cyl_eq q]
  exact id

theorem distinct_crossings (a : ordered σ k) (u : crossAt σ k m i s)
    (v : crossAt σ k m j s) : i = j := by
  obtain ⟨x,y,r,t,ex,ey⟩ := u
  obtain ⟨z,w,b,c,ez,ew⟩ := v
  have l : number m i ≤ number m j := by
    apply (total _ _).resolve_right
    intro h
    rw [r,c,number_cyl,number_cyl] at h
    exact nlt (a w x m h) (ex.symm ▸ ew)
  have q : number m j ≤ number m i := by
    apply (total _ _).resolve_right
    intro h
    rw [t,b,number_cyl,number_cyl] at h
    exact nlt (a y z m h) (ez.symm ▸ ey)
  exact number_inj _ _ ⟨x,r⟩ ⟨z,b⟩ (anti l q)

end Game

end Observation

end Directed
