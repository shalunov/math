import B2StrictCopyBound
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


def boundedStock (V : ZFCModel.{0}) (X K : V.obj) :=
  ∃ a, V.mem a X ∧ V.Ordinal a ∧ ∃ i, V.mem i X ∧ V.Map i K a ∧ foldInj V i

def selectAt (V : ZFCModel.{0}) (X K : V.obj) (φ : Formula) :=
  ∀ f, V.mem f X → ∃ D, V.mem D X ∧ ∃ p, V.mem p X ∧ V.Map p K D ∧ innerChosen V X φ f p

def packAt (V : ZFCModel.{0}) (X K : V.obj) :=
  ∀ f, V.mem f X → ∀ g, V.mem g X → ∀ r, V.mem r X → ∀ s, V.mem s X →
  ∃ D, V.mem D X ∧ ∃ p, V.mem p X ∧ V.Map p K D ∧ fixedPack V X K f g r s p

theorem boundedStock.regular (l : rowLimit V θ H) (h : V.Cofinality θ θ)
    (k : V.mem K (V.app H θ)) (c : boundedStock V (V.app H θ) K)
    (m : V.Map p K (V.app H θ)) :
    ∃ D, V.mem D (V.app H θ) ∧ V.mem p (V.app H θ) ∧ V.Map p K D := by
  obtain ⟨a,y,o,i,_,t,v⟩ := c
  have b := ordinal_in_actual_rank l.ord l.levelsOk (at_top _ _) o y
  have u := l.levelsOk.trans l.ord (at_top _ _)
  have g : V.mem p (V.app H θ) := by
    apply wideRank b h l.levelsOk _ (ZFCModel.trans (sizeOfGraph m) ⟨_,t,(foldInj.iff t).mp v⟩)
    intro z q
    obtain ⟨n,r,rfl⟩ := m.1 _ q
    exact rank_limit_closed_ordered l.levelsOk l.ord l.next (u _ k _ r) (m.2 _ r).1
  obtain ⟨D,d,a₁⟩ := l.ranges _ g
  exact ⟨D,d,g,m.1,fun x y => ⟨(a₁ _ (m.2 _ y).1).mpr ⟨_,u _ k _ y,(m.2 _ y).2⟩,(m.2 _ y).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
