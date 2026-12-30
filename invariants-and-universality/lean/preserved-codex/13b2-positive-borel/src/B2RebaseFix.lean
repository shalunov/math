import B2RebaseInsert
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



structure rebase (V : ZFCModel.{0}) (X Y e A : V.obj) : Prop where
  source : V.isTrans X
  target : V.isTrans Y
  arrow : Elementary V X Y e
  low : V.mem A X
  keeps : V.app e A = A
  fixed : ∀ x, V.mem x A → V.app e x = x

theorem rebase.map (p : rebase V X Y e A) (g₁ : V.mem f X) (b : V.mem B X)
    (w : V.Map (V.app e f) A (V.app e B)) : V.Map f A B := by
  rw [← p.keeps] at w
  exact ((innerEmbedding.ofFull p.arrow p.source p.target).read (relativeTicket.map V 0 1 2)
    (push f (push A (V.env B))) (by rintro (_|_|_); exact g₁; exact p.low; exact b)).mpr w

theorem rebase.eval (p : rebase V X Y e A) (g₁ : V.mem f X)
    (m : V.Map f A B) (w : V.Map (V.app e f) A (V.app e B)) (z : V.mem x A) :
    V.app (V.app e f) x = V.app e (V.app f x) := by
  have t := p.arrow.atPair p.source p.target g₁ (m.2 _ z).2
  rw [p.fixed _ z] at t
  exact map_at w t

theorem rebase.elementary (p : rebase V X Y e A) (g₁ : V.mem f X) (b : V.mem B X)
    (w : Elementary V A (V.app e B) (V.app e f)) : Elementary V A B f := by
  obtain ⟨j,t,l⟩ := fixedRestrict p.arrow p.source p.target b
  have m := p.map g₁ b w.1
  exact wideCancel w t m (fun x z => (l _ (m.2 _ z).1).trans (p.eval g₁ m w.1 z).symm)

theorem rebase.subsetFixed (p : rebase V X Y e A) (a : V.mem b X)
    (v : V.sub (V.app e b) A) : V.sub b A ∧ V.app e b = b := by
  have i : V.sub b A := by
    intro z w
    apply (p.arrow.mem_iff (p.source _ a _ w) p.low).mp
    rw [p.keeps]
    exact v _ ((p.arrow.mem_iff (p.source _ a _ w) a).mpr w)
  refine ⟨i,V.laws.ext _ _ (fun z => ?_)⟩
  constructor
  · intro w
    apply (p.arrow.mem_iff (p.source _ p.low _ (v _ w)) a).mp
    rwa [p.fixed _ (v _ w)]
  intro w
  have l := (p.arrow.mem_iff (p.source _ a _ w) a).mpr w
  rwa [p.fixed _ (i _ w)] at l

end IU13B2.Dyadic.InternalTree.Loom
