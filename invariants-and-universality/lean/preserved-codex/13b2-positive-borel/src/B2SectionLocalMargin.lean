import B2SectionLocalFloor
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


variable {C J' : V.obj}
variable (sp : localSpan V X Y D Z c e j C B N μ ℓ J' K η b A' T' p i' F')
include sp in
theorem localSpan.imageLevel (r : V.Ordinal (V.app e ℓ)) :
    V.mem (V.app e B) Z ∧ stageLevel V Z (V.app b η) (V.app e B) ∧
    V.mem (V.app e ℓ) (V.app b η) := by
  have l := sp.record
  have g := sp.selected
  have eq := (sp.equation _ l.cut).trans l.image
  have m := l.core.critical
  have z := g.source.trans _ l.cut _ m
  have b₀ := l.core.jump
  have y := g.issuer.trans _ l.output _ (l.core.graph.2 _ m).1
  have su := (g.image.sub_iff g.issuer.trans g.target l.target y).mpr b₀
  rw [← l.agrees _ m,← sp.equation _ z] at su
  have t := (g.arrow.mem_iff z l.cap).mpr l.bound
  have o := g.arrow.map_ordinal g.high.trans l.cap l.height
  rw [← eq]
  refine ⟨(g.arrow.1.2 _ l.cut).1,(stageLevel.image g.arrow g.source.trans g.high.trans
    l.cap l.cut).mp l.rank,?_⟩
  rcases V.ord_compare r (ord_mem o t) with u|u
  · rwa [V.laws.ext _ _ (fun k => Iff.intro (su k) (u k))]
  exact o.1 _ t _ u

end IU13B2.Dyadic.InternalTree.Loom
