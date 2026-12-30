import B2WideGraph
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



theorem wideChart.transitiveFixed (h : wideChart V P A T f κ) (t : V.isTrans D)
    (d : V.mem D A) (s' : V.sub D A) : V.app f D = D := by
  apply V.laws.ext
  intro x
  rw [h.c.graph.image d]
  constructor
  · rintro ⟨y,_,v,rfl⟩
    rwa [h.c.fixed t s' _ v]
  intro v
  exact ⟨_,s' _ v,v,h.c.fixed t s' _ v⟩

theorem wideChart.embedded (h : wideChart V P A T f κ) (a : V.mem X A)
    (w : V.mem j A) (t : V.isTrans D) (d : V.mem D A) (sub : V.sub D A)
    (p : chartOn V f X π) (u : Elementary V D X j) :
    Elementary V D (V.app f X) (V.app f j) ∧
      ∀ z, V.mem z D → V.app (V.app f j) z = V.app f (V.app j z) ∧
        V.app π (V.app (V.app f j) z) = V.app j z := by
  obtain ⟨i,e,b⟩ := h.compress a w sub p u
  have m := h.map d a w u.1
  rw [h.transitiveFixed t d sub] at m
  have eq : i = V.app f j := by
    apply V.map_ext e.1 m
    intro x z
    have y := h.eval d a w u.1 (sub _ z) z
    rw [h.c.fixed t sub _ z] at y
    exact (b _ z).1.trans y.symm
  exact eq ▸ And.intro e b


end IU13B2.Dyadic.InternalTree.Loom
