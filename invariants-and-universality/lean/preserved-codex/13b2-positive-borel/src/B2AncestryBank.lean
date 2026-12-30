import B2AncestryRules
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}

def pathBound (V : ZFCModel.{0}) (F : V.obj) (p : V.obj → V.obj → V.obj → Prop) :=
  ∀ i k f, p i k f → V.mem i V.omega ∧ V.mem k V.omega ∧ V.mem f F

theorem pathBound.allMaps (m : V.Map L V.omega U) :
    ∃ F, ∀ J, pathBound V F (pathStep V V.omega L D E J) := by
  obtain ⟨Y,w⟩ := V.cartesian (V.sUnion U) (V.sUnion U)
  have b {i x} (h : V.mem i V.omega) (q : V.mem x (V.app L i)) :
      V.mem x (V.sUnion U) := (V.laws.union_spec _ _).mpr ⟨_,(m.2 _ h).1,q⟩
  refine ⟨V.power Y,?_⟩
  rintro J i k f ⟨a,c,X,Z,g,h,p,_⟩
  rw [← map_at m g,← map_at m h] at p
  have l := (elementary_code.mp p).1
  refine ⟨a,c,(V.laws.power_spec _ _).mpr ?_⟩
  intro t r
  obtain ⟨x,u,rfl⟩ := l.1 _ r
  exact (product_entry w _ _).mpr ⟨b a u,b c (l.2 _ u).1⟩

theorem pathBound.present (p : (Nat → V.obj) → V.obj → V.obj → V.obj → Prop)
    (s₁ : Nat → V.obj)
    (h : V.D (fun s => ∃ i k, s 0 = V.ordered i k ∧ p (fun n => s (n+5)) i k (s 1)))
    (w : pathBound V F (p s₁)) :
    ∃ J, ∀ i k f, StageArrow V J i k f ↔ p s₁ i k f := by
  obtain ⟨Y,r⟩ := V.cartesian V.omega V.omega
  obtain ⟨J,u⟩ := V.relate Y F s₁
    (fun s => ∃ i k, s 0 = V.ordered i k ∧ p (fun n => s (n+2)) i k (s 1)) h
  change V.Rel Y F J (fun z f => ∃ i k, z = V.ordered i k ∧ p s₁ i k f) at u
  refine ⟨J,fun i k f => ?_⟩
  constructor
  · rintro ⟨_,rfl,a⟩
    obtain ⟨x,y,b,c,d⟩ := u.1 _ a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) d
    obtain ⟨i',k',e,s⟩ := (u.2 _ _ b c).mp a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact s
  intro a
  obtain ⟨i₀,k₀,z⟩ := w _ _ _ a
  exact ⟨_,rfl,(u.2 _ _ ((product_entry r _ _).mpr ⟨i₀,k₀⟩) z).mpr ⟨_,_,rfl,a⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
