import B2OwnPlayOld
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}


theorem boardInclusion.bits (ι : Inclusion V N₀) :
    takeBits N₀ (ι.j x) (ι.j n) (ι.j y) ↔ takeBits V x n y := by
  constructor
  · intro h i
    simpa only [ι.mem] using h (ι.j i)
  intro h i
  constructor
  · intro v
    obtain ⟨a,b,rfl⟩ := (ι.members _ _).mp v
    rw [ι.mem,ι.mem]
    exact (h _).mp b
  rintro ⟨v,t⟩
  obtain ⟨a,b,rfl⟩ := (ι.members _ _).mp v
  exact (ι.mem _ _).mpr ((h a).mpr ⟨b,(ι.mem _ _).mp t⟩)

theorem legalLetter.upward (ι : Inclusion V N₀)
    (s : legalLetter V δ V.empty S₁ S₂ x y M₁ J k m) :
    legalLetter N₀ (ι.j δ) N₀.empty (ι.j S₁) (ι.j S₂) (ι.j x) (ι.j y) (ι.j M₁)
      (ι.j J) (ι.j k) (ι.j m) := by
  obtain ⟨_,_,_,_,_,t,w,c⟩ := s
  refine ⟨_,_,_,_,_,(moveTag.lift ι).mpr t,(ι.mem _ _).mpr w,?_⟩
  rcases c with ⟨q,rfl⟩|⟨n,u,r,b,l,v,rfl,h,a,i,j,⟨_,_,_,_,g,o⟩,s⟩
  · exact .inl ⟨(ι.mem _ _).mpr q,ι.zero⟩
  refine .inr ⟨_,_,_,_,(ι.mem _ _).mpr l,(ι.mem _ _).mpr v,ι.succ _,
    (boardInclusion.bits ι).mpr h,(boardInclusion.bits ι).mpr a,(ι.graph _ _ _).mpr i,
    (ι.graph _ _ _).mpr j,⟨_,_,_,_,(moveTag.lift ι).mpr g,(boardInclusion.bits ι).mpr o⟩,?_⟩
  rwa [←ι.ordered,ι.graph]

end IU13B2.Dyadic.InternalTree.Loom
