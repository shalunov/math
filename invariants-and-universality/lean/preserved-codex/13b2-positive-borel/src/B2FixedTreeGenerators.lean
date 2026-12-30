import B2FixedTreeMounted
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

def fixedGenerators (V : ZFCModel.{0}) (X z : V.obj) :=
  ∀ K, V.mem K X → ∃ f, V.mem f X ∧ V.Map f K K ∧
    (∀ t, V.mem t K → V.atPair f t t) ∧
    ∃ B, V.mem B X ∧ ∃ g, V.mem g X ∧ V.Map g K B ∧
    ∀ t y, V.atPair g t y →
      (∃ b, V.atPair t z b) → V.atPair t z y

theorem fixedGenerators.rank (h : Inaccessible V η) (v : levels V η H) :
    fixedGenerators V (V.app H η) V.empty := by
  intro K k
  obtain ⟨I,u⟩ := V.relate K K (V.env K) (fun s => s 0 = s 1) (by sets16410)
  obtain ⟨f,m,d⟩ := select u (fun t w => ⟨t,w,rfl⟩)
  refine ⟨f,rank_map_mem h v k k m,m,?_,?_⟩
  · intro t w
    have t' := (m.2 _ w).2
    rw [← show t = V.app f t from d _ w] at t'
    exact t'
  let B := V.adjoin (V.sUnion (V.sUnion (V.sUnion K))) V.empty
  have b : V.mem B (V.app H η) :=
    (chartBase.rank h v).insert.value (v.trans h.1.1 (at_top _ _))
      (rank_union_mem h v (rank_union_mem h v (rank_union_mem h v k)))
      (v.trans h.1.1 (at_top _ _) _ (rank_omega_mem h v) _ V.laws.infinity.1.1)
  obtain ⟨P,p⟩ := V.relate K B (V.env V.empty)
    (fun s => (∃ z, V.atPair (s 0) (s 2) z) → V.atPair (s 0) (s 2) (s 1)) (by sets16410)
  change V.Rel K B P (fun t y => (∃ z, V.atPair t V.empty z) → V.atPair t V.empty y) at p
  obtain ⟨g,r,w⟩ := select p (by
    intro t l
    by_cases a : ∃ z, V.atPair t V.empty z
    · obtain ⟨z,e⟩ := a
      have b' := (V.laws.union_spec _ _).mpr (show ∃ t, V.mem t K ∧ V.mem (V.ordered V.empty z) t from ⟨_,l,e⟩)
      exact ⟨z,(V.adjoin_iff _ _ _).mpr (.inl ((V.laws.union_spec _ _).mpr
        ⟨_,(V.laws.union_spec _ _).mpr ⟨_,b',(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
        (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩)),fun _ => e⟩
    exact ⟨V.empty,(V.adjoin_iff _ _ _).mpr (.inr rfl),fun q => (a q).elim⟩)
  refine ⟨_,b,g,rank_map_mem h v k b r,r,?_⟩
  intro t y q
  rw [← map_at r q]
  exact w _ (pair_domain r q).1

end IU13B2.Dyadic.InternalTree.Loom
