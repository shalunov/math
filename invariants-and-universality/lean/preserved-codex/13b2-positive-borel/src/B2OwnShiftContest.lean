import B2OwnShiftTree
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



/-- Opposite answers against all ground reply strategies and all collapse
    lead strategies on one unchanged tree. -/
structure shiftedContest (a : actualAlphabet V δ) (ξ X : V.obj) : Prop where
  base : ∀ x y, levelTree V ξ (sectionLevels V X x y)
  image : ∀ x y, levelTree a.ext (a.emb.j ξ) (sectionLevels a.ext (a.emb.j X) x y)
  reply : ∀ f, ReplyCausal V f → ∃ x, V.mem x (C V) ∧ ¬ordinalProjection V ξ X x (V.app f x)
  lead : ∀ f, LeadCausal a.ext f → ∃ y, a.ext.mem y (C a.ext) ∧
    ordinalProjection a.ext (a.emb.j ξ) (a.emb.j X) (a.ext.app f y) y

theorem boardCase.contest (u : boardCase G a₀ d c ξ P Q) : ∃ X, shiftedContest a₀ ξ X := by
  rcases u.opposed with h|⟨r,l⟩
  · obtain ⟨X,t⟩ := delayedTree.make V ξ P
    obtain ⟨D,m,s⟩ := dropBit_exists V
    obtain ⟨D',m',s'⟩ := dropBit_exists a₀.ext
    obtain ⟨r,l⟩ := h D D' ⟨m,s⟩ ⟨m',s'⟩
    have y := t.image a₀.emb
    refine ⟨X,t.levels (fun x z => (u.base x z).1),y.levels (fun x z => (u.image x z).1),?_,?_⟩
    · intro f v
      obtain ⟨x,w,p,_⟩ := r f v
      exact ⟨x,w,fun q => p ((t.projection (s _ w)).mp q)⟩
    intro f v
    obtain ⟨x,w,p,_⟩ := l f v
    exact ⟨x,w,(y.projection (s' _ (v.1.2 _ w).1)).mpr p⟩
  refine ⟨Q,fun x z => (u.base x z).2,fun x z => (u.image x z).2,?_,?_⟩
  · intro f v
    obtain ⟨x,w,p,_⟩ := r f v
    exact ⟨x,w,p⟩
  intro f v
  obtain ⟨x,w,p,_⟩ := l f v
  exact ⟨x,w,p⟩

end IU13B2.Dyadic.InternalTree.Loom
