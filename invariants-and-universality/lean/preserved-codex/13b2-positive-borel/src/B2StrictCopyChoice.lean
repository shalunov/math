import B2StrictCopySmall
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


theorem selectAt.regular (l : rowLimit V θ H) (h : V.Cofinality θ θ)
    (k : V.mem K (V.app H θ)) (c : boundedStock V (V.app H θ) K) (φ : Formula) :
    selectAt V (V.app H θ) K φ := by
  let X := V.app H θ
  intro f _
  obtain ⟨D,u⟩ := V.relate K X (push X (V.env f))
    (fun s => ∀ z, V.mem z (s 2) →
      (∃ x, V.atPair (s 3) (s 0) x ∧ innerSat V (s 2) φ z x) →
      ∃ x, V.atPair (s 3) (s 0) x ∧ innerSat V (s 2) φ (s 1) x) (by
      apply ZFCModel.D.every
      apply ZFCModel.D.imp
      · sets16410
      apply ZFCModel.D.imp
      · apply ZFCModel.D.some
        apply ZFCModel.D.both
        · sets16410
        exact innerSat.definable V φ 7 1 0
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · sets16410
      exact innerSat.definable V φ 7 3 0)
  change V.Rel K X D (fun t y => ∀ z, V.mem z X →
    (∃ x, V.atPair f t x ∧ innerSat V X φ z x) → ∃ x, V.atPair f t x ∧ innerSat V X φ y x) at u
  obtain ⟨p,m,z⟩ := select u (by
    intro t _
    by_cases b : ∃ y, V.mem y X ∧ ∃ x, V.atPair f t x ∧ innerSat V X φ y x
    · obtain ⟨y,l,w⟩ := b
      exact ⟨y,l,fun _ _ _ => w⟩
    exact ⟨K,k,fun y l w => (b ⟨y,l,w⟩).elim⟩)
  obtain ⟨B,b,px,g⟩ := c.regular l h k m
  refine ⟨B,b,p,px,g,?_⟩
  intro t y w
  rw [← map_at m w]
  exact z _ (pair_domain m w).1

theorem packAt.regular (l : rowLimit V θ H) (h : V.Cofinality θ θ)
    (k : V.mem K (V.app H θ)) (c : boundedStock V (V.app H θ) K) :
    packAt V (V.app H θ) K := by
  let X := V.app H θ
  intro f _ g _ r _ s _
  obtain ⟨D,t⟩ := V.relate K X (push X (push K (push f (push g (push r (V.env s))))))
    (fun u => ∀ z, V.mem z (u 2) → fixedBundle V (u 3) (u 4) (u 5) (u 6) (u 7) (u 0) z →
      fixedBundle V (u 3) (u 4) (u 5) (u 6) (u 7) (u 0) (u 1))
    (by unfold fixedBundle fixedProjection; sets16410)
  change V.Rel K X D (fun i y => ∀ z, V.mem z X → fixedBundle V K f g r s i z →
    fixedBundle V K f g r s i y) at t
  obtain ⟨p,m,u⟩ := select t (by
    intro i _
    by_cases a : ∃ y, V.mem y X ∧ fixedBundle V K f g r s i y
    · obtain ⟨y,b,w⟩ := a
      exact ⟨y,b,fun _ _ _ => w⟩
    exact ⟨K,k,fun z w b => (a ⟨z,w,b⟩).elim⟩)
  obtain ⟨B,b,px,g₁⟩ := c.regular l h k m
  refine ⟨B,b,p,px,g₁,?_⟩
  intro i y p'
  rw [← map_at m p']
  exact u _ (pair_domain m p').1

end IU13B2.Dyadic.InternalTree.Loom
