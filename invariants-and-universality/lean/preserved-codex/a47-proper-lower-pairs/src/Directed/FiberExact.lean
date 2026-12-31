import Directed.FiberCost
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

structure Frame (σ : Real M → Real M) (f : Fn M) : Prop where
  map : MapD σ
  level : Inside f
  up : ∀ j, j ≤ f j
  reads : ∀ j X Y, Agree X Y (f j) → Agree (σ X) (σ Y) j

def stripAt (σ : Real M → Real M) (j v : N M) (X : Real M) := v = Cyl (σ X) j
def bandAt (σ : Real M → Real M) (R : Real M) (j : N M) := stripAt σ j (Cyl R j)

theorem Frame.bandD (h : Frame σ f) (t : RV A x) (i : Num A p) (r : RV A y) :
    D A (fun z => bandAt σ (x z) (p z) (y z)) :=
  (cylD t i).eq (cylD (h.map r) i)

theorem Frame.bandL (h : Frame σ f) (R : Real M) (j : N M) :
    Local (f j) (bandAt σ R j) :=
  fun X Y e v => Eq.trans v (cyl_eq (h.reads j X Y e))

theorem Frame.band_pos (h : Frame σ f) (X : Real M) (j : N M) :
    0 < size (bandAt σ (σ X) j) (f j) := by
  have d : Region M (bandAt σ (σ X) j) :=
    fun y => h.bandD (RV.const _) (Num.const _) y
  obtain ⟨_,a⟩ := size_card d (f j)
  obtain ⟨i,t,_⟩ := (a.2 (Cyl X (f j))).mp ⟨X,rfl,rfl⟩
  exact llt (zle _) t

theorem Frame.tables (h : Frame σ f) (k : N M) :
    RowsAt σ (fun _ => True) (fun j => plus k (f j)) (stripAt σ) where
  level := graph_exists ((Num.const _).add ((FnV.fixed h.level).call (Num.norm (V.root M))))
  test := fun j v x => v.eq (cylD (h.map x) j)
  clopen := fun j _ X Y e v => Eq.trans v (cyl_eq (h.reads j X Y
    (fun i l => e i (tll l (leQ _ _)))))
  disjoint := fun _ _ _ _ a b => Eq.trans a (Eq.symm b)
  correct := fun _ => (rank_thin (blank M) _).sub fun _ u =>
    (u (fun _ => ⟨fun a => ⟨trivial,a⟩,And.right⟩)).elim

theorem shadows_equal (ad : AD M) (h : Frame σ f) (X : Real M)
    (w : shadows f (bandAt σ (σ X)) W) :
    law (decodeLaw W) (fun y => σ y = σ X) := by
  let L := fun j x => bandAt σ (σ X) j (decodeLaw W x)
  have d : ChoiceDef M L := fun i x =>
    h.bandD (RV.const _) i (lawD (RV.const W) x)
  have u (i) : AE (L i) := by
    apply shadows_full (fun j x => h.bandD (RV.const _) j x)
      (h.bandL _) (h.band_pos X) w (h.bandL _ i)
    intro j v y g
    exact cyl_eq (fun a b => agreeCyl (a:=σ X) (b:=σ y)
      (by rw [show Cyl (σ X) j = Cyl (σ y) j from g];exact own _ _) a
      (tll b (ll (h.up _) v)))
  apply (all_fair ad d u).mono
  intro y a
  apply Real.by_bit
  intro i
  have q : Cyl (σ X) (S i) = Cyl (σ (decodeLaw W y)) (S i) := a _
  exact (agreeCyl (a:=σ X) (b:=σ (decodeLaw W y)) (n:=S i)
    (by rw [q];exact own _ _) _ (next i)).symm

end Game

end Observation

end Directed
