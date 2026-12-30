import B2FixedTreePart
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

theorem fixedLevels.diagram (p : fixedLevels V L I J U F Q L') :
    ∃ J', OriginalTreeDiagram V L' I J' (V.power (V.sUnion F)) ∧
      fixedOver V L' I J' L J U F ∧
      ∀ i k j f, V.mem i V.omega → V.mem k V.omega → TreeStep V I i k →
        StageArrow V J i k j → (StageArrow V J' i k f ↔ fixedPart V (V.app L' i) j f) := by
  obtain ⟨J',t,b⟩ := p.table
  have h := p.frame.diagram
  have liftArrow i k j f (iw : V.mem i V.omega) (kw : V.mem k V.omega)
      (s : TreeStep V I i k) (r : StageArrow V J i k j) :
      StageArrow V J' i k f ↔ fixedPart V (V.app L' i) j f := by
    rw [t]
    constructor
    · rintro ⟨_,_,_,j',r',a⟩
      rw [h.unique _ _ _ _ r r']
      exact a
    exact fun a => ⟨iw,kw,s,_,r,a⟩
  have data i k j f (iw : V.mem i V.omega) (kw : V.mem k V.omega)
      (s : TreeStep V I i k) (r : StageArrow V J i k j) (a : StageArrow V J' i k f) :
      Elementary V (V.app L' i) (V.app L' k) f ∧
        ∀ x, V.mem x (V.app L' i) → V.app f x = V.app j x := by
    obtain ⟨y,z,e⟩ := p.arrow iw kw s r
    rw [((liftArrow _ _ _ _ iw kw s r).mp a).unique z]
    exact e
  refine ⟨J',⟨p.trans,?_,?_,?_,?_,b⟩,
    ⟨p.frame.levels,h,p.inside _ V.laws.infinity.1.1,?_⟩,liftArrow⟩
  · intro i k iw kw s
    obtain ⟨j,r⟩ := h.arrow _ _ iw kw s
    obtain ⟨f,a,_⟩ := p.arrow iw kw s r
    exact ⟨f,(liftArrow _ _ _ _ iw kw s r).mpr a⟩
  · intro i k f iw kw s a
    obtain ⟨j,r⟩ := h.arrow _ _ iw kw s
    exact (data _ _ _ _ iw kw s r a).1
  · intro i k f g a v
    obtain ⟨iw,kw,s,j,r,w⟩ := (t _ _ _).mp a
    exact w.unique ((liftArrow _ _ _ _ iw kw s r).mp v)
  · intro i k n f g u iw kw nw s m a v r x z
    obtain ⟨j,w⟩ := h.arrow _ _ iw kw s
    obtain ⟨l,y⟩ := h.arrow _ _ kw nw m
    obtain ⟨_,_,q,b',w',_⟩ := (t _ _ _).mp r
    obtain ⟨e,eq⟩ := data _ _ _ _ iw kw s w a
    rw [(data _ _ _ _ iw nw q w' r).2 _ z,
      (data _ _ _ _ kw nw m y v).2 _ (e.1.2 _ z).1,eq _ z]
    exact h.cocycle _ _ _ _ _ _ iw kw nw s m w y w' _ (h.ranks _ iw _ (p.inside _ iw) _ z)
  intro i k f j iw kw s a r
  exact ⟨p.value _ _ _ iw kw s r,fun x m => ((data _ _ _ _ iw kw s r a).2 x m).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
