import B2StrictCopyCollapse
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


def seedGenerators (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ K, V.mem K X →
    (∃ g, V.mem g X ∧ V.Map g K K ∧ ∀ t, V.mem t K → V.atPair g t t) ∧
    (∀ x, V.mem x X → ∃ D, V.mem D X ∧ ∃ f, V.mem f X ∧ V.Map f K D ∧
      ∀ t, V.mem t K → V.atPair f t x) ∧
    (∀ A, V.mem A X → V.sub K A → ∀ a, V.mem a X → ∀ i, V.mem i X →
      V.Map i A a → foldInj V i → V.Ordinal a → boundedStock V X K)

theorem seedGenerators.limit (r : rowLimit V θ H) : seedGenerators V (V.app H θ) := by
  have t := r.levelsOk.trans r.ord (at_top _ _)
  intro K k
  refine ⟨?_,?_,?_⟩
  · obtain ⟨I,u⟩ := V.relate K K (V.env K) (fun s => s 0 = s 1) (by sets16410)
    obtain ⟨f,m,d⟩ := select u (fun t w => ⟨t,w,rfl⟩)
    refine ⟨f,r.function k k m,m,?_⟩
    intro t w
    have p := (m.2 _ w).2
    rwa [← show t = V.app f t from d _ w] at p
  · intro x w
    have p := t _ (rank_limit_closed_ordered r.levelsOk r.ord r.next w w) _
      ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
    obtain ⟨f,m,d⟩ := IU1796.History.constant_graph K
      (show V.mem x (V.pair x x) from (V.laws.pair_spec _ _ _).mpr (.inr rfl))
    refine ⟨_,p,f,r.function k p m,m,?_⟩
    intro t w
    have q := (m.2 _ w).2
    rwa [d _ w] at q
  intro A _ s' a z i _ g f o
  obtain ⟨p,m,d⟩ := chartRestrict g s' (fun _ l => l)
  refine ⟨a,z,o,p,r.function k z m,m,(foldInj.iff m).mpr ?_⟩
  intro x y w u eq
  rw [d _ w,d _ u] at eq
  exact (foldInj.iff g).mp f _ _ (s' _ w) (s' _ u) eq

end IU13B2.Dyadic.InternalTree.Loom
