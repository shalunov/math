import B2TallCover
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


def boundedOmega (V : ZFCModel.{0}) (κ : V.obj) :=
  ∀ f, V.Map f V.omega κ → ∃ β, V.mem β κ ∧ ∀ n, V.mem n V.omega → V.mem (V.app f n) β

theorem boundedOmega.regular (c : V.Cofinality κ κ) (m : V.mem V.omega κ) :
    boundedOmega V κ := by
  intro f g
  by_contra no
  apply c.2.2 _ m
  refine ⟨_,g,fun x p => ?_⟩
  by_contra nb
  apply no
  refine ⟨_,p,fun i q => ?_⟩
  rcases c.1.1.2.2 _ _ p (g.2 _ q).1 with t|t
  · exact (nb ⟨_,q,.inl t⟩).elim
  exact t.resolve_left (fun l => nb ⟨_,q,.inr l⟩)

theorem boundedOmega.values (s₁ : boundedOmega V κ) (m : V.mem V.omega κ) (c : Count V D)
    (a : V.Map f D κ) : ∃ β, V.mem β κ ∧ ∀ x, V.mem x D → V.mem (V.app f x) β := by
  by_cases y : ∃ z, V.mem z D
  · obtain ⟨g,t,p⟩ := V.onto_of_small c y
    obtain ⟨E,w⟩ := V.relate V.omega κ (push g (V.env f))
      (fun s => ∃ x, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) x (s 1)) (by sets16410)
    change V.Rel V.omega κ E (fun n b => ∃ x, V.atPair g n x ∧ V.atPair f x b) at w
    obtain ⟨r,e,u⟩ := select w (by
      intro n v
      obtain ⟨i,d⟩ := t.2 n v
      exact ⟨_,(a.2 _ i).1,_,d,(a.2 _ i).2⟩)
    obtain ⟨β,k₀,l⟩ := s₁ _ e
    refine ⟨_,k₀,?_⟩
    intro x z
    obtain ⟨n,b,rfl⟩ := p _ z
    obtain ⟨_,i,j⟩ := u _ b
    rw [map_at t i,map_at a j]
    exact l _ b
  exact ⟨_,m,fun x z => (y ⟨x,z⟩).elim⟩

end IU13B2.Dyadic.InternalTree.Loom
