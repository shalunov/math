import B2LocalEventConstants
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


variable {S₀ : returnData V} {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


theorem ownedBridge.largeQuotient (a : ownedBridge V X A k w S₀)
    (p : upperPath V Z X j δ H) (c : chartLists V Z)
    (ed : V.mem η δ) (x : widthGuard V X V.omega η)
    (u : V.mem A X) (v : stageLevel V X η A) (l : V.mem w X) :
    ∃ T L q i, ownedQuotient V Z X j δ H A η k w T L q S₀ ∧ fiberConstants V X T S₀.K q i ∧
      subtreeQuotient V X T i S₀.I S₀.K S₀.E S₀.F L q := by
  obtain ⟨T,L,q,d⟩ := a.fullRows p c ed x u v l
  obtain ⟨i,t⟩ := d.constants
  exact ⟨_,_,_,_,d,t,d.quotient t⟩

include q₀ in
theorem ownedQuotient.binary (i : ownedIndex V A S₀ a D) (j₀ : ownedIndex V A S₀ b C)
    (x : V.mem g₀ X) (y : V.mem g₁ X) (m : V.Map g₀ D X) (n : V.Map g₁ C X)
    (z₀ : V.sub R S₀.Z) (r : V.mem R X) (u : ShortBinaryTest V g₀ g₁ R false) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b) ↔ V.atPair (V.app S₀.f R) a b := by
  obtain ⟨_,t,h⟩ := q₀.bridge.binary.total
  have g := (h.2 _ ((t _).mpr ⟨r,z₀⟩)).2
  obtain ⟨_,e,f⟩ := q₀.bridge.binary.read _ _ g
  have d := f _ ((product_entry q₀.bridge.squares _ _).mpr ⟨i.label,j₀.label⟩)
  rw [← map_at q₀.bridge.core.graph e] at d
  refine (q₀.mem _ _ (q₀.map.2 _ (q₀.rep i x m)).2 _ _
    (q₀.map.2 _ (q₀.rep j₀ y n)).2).symm.trans ⟨?_,?_⟩
  · rintro ⟨_,_,_,_,Y,B,l,k,v,j',s⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) k
    have eq := V.laws.ext _ _ fun z => (v z).trans (u z).symm
    subst Y
    exact d.mp ((map_at h j').symm ▸ s)
  exact fun a' => ⟨_,_,_,_,_,_,rfl,rfl,u,g,d.mpr a'⟩

end IU13B2.Dyadic.InternalTree.Loom
