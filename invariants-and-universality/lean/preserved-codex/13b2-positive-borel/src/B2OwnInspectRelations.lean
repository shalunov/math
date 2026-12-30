import B2OwnInspectFields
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


theorem sampleView.graph (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (g : atSample V U Z F D R π x y) (h : atSample V U Z F D R π u v) (l : atSample V U Z F D R π a b)
    (y₀ : V.mem y Y) (v₀ : V.mem v Y) (b₀ : V.mem b Y) :
    V.atPair y v b ↔ V.atPair x u a := by
  apply p.shared (p.more (p.more (p.more p.fields l) h) g) _ (emCrossCommon.atPair 0 1 2)
  · simp [inspectTests]
  rintro (_|_|_|n)
  · exact y₀
  · exact v₀
  · exact b₀
  exact p.run.new.domain.slots n

theorem sampleView.share (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (g : atSample V U Z F D R π x y) (h : atSample V U Z F D R π u v) (l : atSample V U Z F D R π a b) (d : atSample V U Z F D R π i j)
    (y₀ : V.mem y Y) (v₀ : V.mem v Y) (b₀ : V.mem b Y) (j₀ : V.mem j Y) :
    shareEntry V y v b j ↔ shareEntry V x u a i := by
  apply p.shared (p.more (p.more (p.more (p.more p.fields d) l) h) g) _ shareEntry.form
  · simp [inspectTests]
  rintro (_|_|_|_|n)
  · exact y₀
  · exact v₀
  · exact b₀
  · exact j₀
  exact p.run.new.domain.slots n

theorem sampleView.answer (p : sampleView V κ H γ β B X Y K J U N Z F T π L A s t D R)
    (g : atSample V U Z F D R π x y) (h : atSample V U Z F D R π i j)
    (y₀ : V.mem y Y) (j₀ : V.mem j Y) (c₀ : V.mem c (s 0)) :
    roomAnswer V Y s j c y ↔ roomAnswer V X s i c x := by
  have r := p.run
  have e := p.ofLow (r.agreement.ranks.trans r.ord (below_top r.cap) _ r.agreement.low _ c₀)
  have t := p.transfer (p.more (p.more (p.more p.fields h) g) e)
    (by simp [inspectTests] : roomQuestion ∈ inspectTests)
  have b := r.new.domain.tr _ (r.new.domain.slots 0) _ c₀
  exact (r.new.question b y₀ j₀).symm.trans
    (t.trans (r.old.question ((p.inside e).mp b) ((p.inside g).mp y₀) ((p.inside h).mp j₀)))

end IU13B2.Dyadic.InternalTree.Loom
