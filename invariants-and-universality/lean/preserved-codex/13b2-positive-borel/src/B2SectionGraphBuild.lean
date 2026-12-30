import B2SectionGraphRecipe
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


def sectionBuild (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ D, V.mem D X → ∀ Z, V.mem Z X → ∀ U, V.mem U X → ∀ H, V.mem H X →
  ∀ A, V.mem A X → ∀ B, V.mem B X →
    ∃ R, V.mem R X ∧ V.Rel D Z R (sectionValue V U H A B)

theorem sectionBuild.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun X _ => sectionBuild V X) := by
  unfold sectionBuild
  repeat' first | apply relativeTicket.each | apply relativeTicket.some
  refine relativeTicket.congr (C₁ := fun _ s => (∀ t, V.mem t (s 0) → ∃ x, V.mem x (s 6) ∧ ∃ y, V.mem y (s 5) ∧ t = V.ordered x y) ∧
    ∀ x, V.mem x (s 6) → ∀ y, V.mem y (s 5) → (V.atPair (s 0) x y ↔ sectionValue V (s 4) (s 3) (s 2) (s 1) x y)) ?_ ?_
  repeat' first | apply sectionValue.ticket |
    apply relativeTicket.both | apply relativeTicket.inside | apply relativeTicket.hit |
    apply relativeTicket.iff | apply relativeTicket.atPair | apply relativeTicket.pair
  intro _ _
  unfold ZFCModel.Rel
  exact and_congr (forall_congr' fun _ => imp_congr_right fun _ => exists_congr fun _ => exists_and_left.symm)
    ⟨fun h x y a b => h x a y b,fun h x a y b => h x y a b⟩

theorem rowLimit.section (r : rowLimit V κ W) : sectionBuild V (V.app W κ) := by
  intro D d Z z U _ H _ A _ B _
  obtain ⟨R,s⟩ := V.relate D Z (push U (push H (push A (V.env B))))
    (fun s => sectionValue V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold sectionValue branchValue; sets16410)
  exact ⟨_,r.rel d z s,s⟩

end IU13B2.Dyadic.InternalTree.Loom
