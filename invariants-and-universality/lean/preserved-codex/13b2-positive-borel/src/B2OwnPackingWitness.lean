import B2OwnPackingRetract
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


def packedWitness (V : ZFCModel.{0}) (B R : V.obj) (p : Formula) :=
  ∀ z y, V.atPair R (V.ordered z z) y → V.mem y B ∧
    (stackedTruth V B p (V.ordered y z) → ∀ x, V.mem x B → stackedTruth V B p (V.ordered x z))

theorem packedWitness.make (u : V.sub B W) (d : V.mem b B) (p : V.Product W W P)
    (φ : Formula) : ∃ R, V.Map R P W ∧ packedWitness V B R φ := by
  obtain ⟨_,c⟩ := V.relate P W (V.env B)
    (fun s => V.mem (s 1) (s 2) ∧ ∀ z, s 0 = V.ordered z z →
      ∀ a, a = V.ordered (s 1) z → stackedTruth V (s 2) φ a →
        ∀ x, V.mem x (s 2) → ∀ e, e = V.ordered x z → stackedTruth V (s 2) φ e)
    (by repeat' first | apply stackedTruth.definable | apply ZFCModel.D.both |
      apply ZFCModel.D.every | apply ZFCModel.D.imp | sets16410)
  change V.Rel P W _ (fun i y => V.mem y B ∧ ∀ z, i = V.ordered z z →
    ∀ a, a = V.ordered y z → stackedTruth V B φ a →
      ∀ x, V.mem x B → ∀ e, e = V.ordered x z → stackedTruth V B φ e) at c
  obtain ⟨R,m,e⟩ := select c (by
    intro i l
    obtain ⟨z,_,_,_,rfl⟩ := (p _).mp l
    by_cases q : ∃ y, V.mem y B ∧ ¬ stackedTruth V B φ (V.ordered y z)
    · obtain ⟨y,h,k⟩ := q
      refine ⟨_,u _ h,h,?_⟩
      rintro z' i _ rfl r
      rw [← (ordered_inj i).1] at r
      exact (k r).elim
    refine ⟨_,u _ d,d,?_⟩
    rintro z' i _ _ _ x f _ rfl
    rw [← (ordered_inj i).1]
    exact Classical.byContradiction fun l => q ⟨x,f,l⟩)
  refine ⟨R,m,?_⟩
  intro z y a
  rw [← map_at m a]
  have r := e _ (pair_domain m a).1
  exact ⟨r.1,fun s x h => r.2 z rfl _ rfl s x h _ rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
