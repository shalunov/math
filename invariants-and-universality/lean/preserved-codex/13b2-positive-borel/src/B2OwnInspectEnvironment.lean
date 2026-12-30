import B2OwnInspectRelations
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


theorem sampleView.natural (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (a : V.mem m V.omega) : V.mem m Y :=
  p.run.new.domain.tr _ p.run.new.domain.omega _ a

theorem sampleView.padded (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (g : atSample V U Z F D R π x y) (y₀ : V.mem y Y) (my : V.Map y V.omega W)
    (mx : V.Map x V.omega W') (w : paddedMap V m y) : paddedMap V m x := by
  intro i d u
  apply map_at mx
  apply (p.graph g (p.digit d) (p.digit V.laws.infinity.1.1) y₀
    (p.natural d) (p.natural V.laws.infinity.1.1)).mp
  exact w i d u ▸ (my.2 _ d).2

theorem sampleView.env (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (g : atSample V U Z F D R π x y) (y₀ : V.mem y Y)
    (e : atSample V U Z F D R π i j) (j₀ : V.mem j Y) (oi : V.Ordinal i) (oj : V.Ordinal j)
    (old : relativeLast V (sharpMarkedDefBase V B) i W)
    (new : relativeLast V (sharpMarkedDefBase V B) j W')
    (ne : W ≠ V.empty) (ne' : W' ≠ V.empty) :
    V.Map y V.omega W' ↔ V.Map x V.omega W := by
  have t := p.transfer (p.more (p.more p.fields e) g)
    (by simp [inspectTests] : roomStock ∈ inspectTests)
  exact (p.run.new.stock oj j₀ new ne' y₀).symm.trans
    (t.trans (p.run.old.stock oi ((p.inside e).mp j₀) old ne ((p.inside g).mp y₀)))

end IU13B2.Dyadic.InternalTree.Loom
