import B2SectionHistoryMinimal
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


variable (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
include s₃ in
theorem stagePreparation.readRoot (b₀ : V.sub B (V.app D V.empty)) (W : V.obj) :
    readTerminal V V.omega B Q D R W (V.app D V.empty) := by
  have z := V.laws.infinity.1.1
  have d := s₃.collapsed.copy.placed.tree.diagram
  have a : TreeStep V I V.empty V.empty := .inl rfl
  obtain ⟨u,p⟩ := d.arrow _ _ z z a
  have g := d.admissible _ _ _ z z a p
  have q := d.cocycle _ _ _ _ _ _ z z z a a p p p
  have id₀ {x} (m : V.mem x (V.app L V.empty)) : V.app u x = x :=
    g.2.1 _ _ (g.1.2 _ m).1 m (q _ m).symm
  have ty := d.ranks _ z
  have m := (s₃.full.2 _ z).1
  obtain ⟨e,l,r⟩ := fixedRestrict g ty ty m
  rw [id₀ m] at l
  apply readTerminal.start ((s₃.readAtCode z).mpr ⟨b₀,s₃.root,s₃.root.target,l,?_⟩) W
  intro x n
  have h := (s₃.root.arrow.1.2 _ n).1
  rw [r _ h,id₀ (ty _ m _ h),s₃.reads _ n,s₃.collapsed.copy.family.start]

end IU13B2.Dyadic.InternalTree.Loom
