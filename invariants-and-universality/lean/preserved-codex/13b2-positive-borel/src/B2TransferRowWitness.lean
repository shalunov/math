import B2TransferRowGround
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


theorem upperPath.variation {C : V.obj}
    (p : upperPath V D X j δ W) (nw : V.mem n V.omega)
    (a : codes V n D R) (b : codes V n X U) (v : pairedRelation V n D X R U C E)
    (e : V.mem η δ) (u : V.mem A X) (t : stageLevel V X η A)
    (l : V.mem P A) (fx : V.mem f X) (m : V.Map f P U)
    (c : chartLists V D) (iw : V.mem i n) (q : IU13B1.Large.project V n X E i L) :
    ∃ g, V.mem g X ∧ V.Map g P U ∧ ∀ x, V.mem x P →
      IU13B1.Large.column V n X (V.app f x) (V.app g x) i ∧
      (V.mem (V.app f x) L ↔ V.mem (V.app g x) E) := by
  have s := c.moved p.target p.arrow
  have d : V.mem δ X := p.fixed ▸ (p.arrow.1.2 _ p.height).1
  have r : variationScheme V X (V.app j δ) E :=
    ((v.variation a b p.source p.target (p.source _ c.omega) (p.target _ s.omega) nw).move
      p.arrow nw p.height).mp (p.root.variation c C)
  rw [p.fixed] at r
  have px := p.target _ u _ l
  have nx := p.target _ s.omega _ nw
  have read {x y} (h : V.mem x P) (w : V.mem y X) := chosenVariation.actual s b (v.bounds a b).2 m q h nw w
  obtain ⟨g,gx,g₀,g₁⟩ := r _ (p.target _ d _ e) e _ u t _ px l _ fx _ nx _
    (p.target _ nx _ iw) (by
      obtain ⟨g',w,y⟩ := fiberAlter.witness b m q
      intro z _ h
      have x := s.tuple nw ((b _).mp (w.2 _ h).1)
      exact ⟨_,x,(read h x).mpr (y _ h)⟩)
  have z := (nativeMap.iff s gx).mp g₀
  have l' (x) (h : V.mem x P) : IU13B1.Large.column V n X (V.app f x) (V.app g x) i ∧
      (V.mem (V.app f x) L ↔ V.mem (V.app g x) E) := by
    obtain ⟨_,y,o,p'⟩ := g₁ _ (p.target _ px _ h) h
    rw [map_at z o]
    exact (read h y).mp p'
  exact ⟨_,gx,⟨z.1,fun _ h => ⟨(b _).mpr (l' _ h).1.2.1,(z.2 _ h).2⟩⟩,l'⟩

end IU13B2.Dyadic.InternalTree.Loom
