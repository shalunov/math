import B2ShiftChildren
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

/-- Keep the original test and its missed-child conclusion. Each
    saved opening also has a genuine two-map copy at arbitrarily
    high legal children of that opening. -/
def compareTest (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X ξ τ W A j i K L Q : V.obj) (x y : a.ext.obj) :=
  mountedTest G a d c X ξ τ W A j i K L Q x y ∧
  ∀ θ, V.Ordinal θ → V.mem δ θ → ∀ m κ N β μ Y Z I J,
    savedOpening G a d c X τ W A j i K L Q θ m κ N β μ Y Z I J →
    ∀ ν, V.mem ν δ → ∃ e m' ρ, V.mem ν ρ ∧ V.mem μ ρ ∧ V.mem ρ δ ∧
      copiedChild G a d c X ξ τ W A j i K L Q θ m κ μ Y Z x y I J e m' ρ ∧
      missedChild G a d c X ξ τ W A j i K L Q θ m κ μ Y Z x y I J e m' ρ

theorem mountedTest.compare
    (u : mountedTest G a₀ d c X ξ τ W A j i K L Q xx yy) :
    compareTest G a₀ d c X ξ τ W A j i K L Q xx yy := by
  refine ⟨u,?_⟩
  intro θ o dt m κ N β μ Y Z I J st ν nd
  obtain ⟨e,m',t,up,lt,k,h,w⟩ := u.2 θ o dt m κ N β μ Y Z I J st ν nd
  exact ⟨e,m',t,up,lt,k,h.copied,w⟩

theorem fixedRootSigns.copyTests (h : fixedRootSigns G a₀ d c ξ P Q) :
    (∃ γ H A j i τ W A₁ B₁ b B K L Q₁, firstBook G a₀ P ξ γ H A j i τ W A₁ B₁ b B K L Q₁ ∧
      ∀ d₁ d₂, dropped V d₁ → dropped a₀.ext d₂ →
      testMachines a₀.ext (fun x y => compareTest G a₀ d c P ξ τ W A₁ j i K L Q₁ y
        (a₀.ext.app d₂ x))) ∨
    (∃ γ H A j i τ W A₁ B₁ b B K L Q₁, firstBook G a₀ Q ξ γ H A j i τ W A₁ B₁ b B K L Q₁ ∧
      testMachines a₀.ext (compareTest G a₀ d c Q ξ τ W A₁ j i K L Q₁)) := by
  rcases h with ⟨γ,H,A,j,i,τ,W,A₁,B₁,b,B,K,L,Q₁,t,m⟩|⟨γ,H,A,j,i,τ,W,A₁,B₁,b,B,K,L,Q₁,t,m⟩
  · refine .inl ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,t,?_⟩
    intro d₁ d₂ v w
    exact (m _ _ v w).restrictWitness (fun _ _ => mountedTest.compare)
  exact .inr ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,t,m.restrictWitness (fun _ _ => mountedTest.compare)⟩

end IU13B2.Dyadic.InternalTree.Loom
