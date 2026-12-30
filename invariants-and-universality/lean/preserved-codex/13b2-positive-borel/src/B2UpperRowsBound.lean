import B2PaddedOpening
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


theorem regularSmallImage {g₀ : V.obj} (h : V.Cofinality ρ ρ)
    (w : V.mem α ρ) (d : V.AtMost D α) (m : V.Map g₀ D ρ) :
    ∃ β, V.mem β ρ ∧ ∀ x, V.mem x D → V.mem (V.app g₀ x) β := by
  by_cases z : ∃ x, V.mem x D
  · obtain ⟨f,c,u⟩ := V.onto_of_small d z
    obtain ⟨g,b,a⟩ := actual_seed_pull_function c m
    by_contra no
    apply h.2.2 _ w
    refine ⟨g,b,?_⟩
    intro y v
    by_contra bad
    apply no
    refine ⟨y,v,?_⟩
    intro x t
    obtain ⟨i,q,rfl⟩ := u x t
    rw [← map_at b ((a _ _).mpr ⟨_,(c.2 _ q).2,(m.2 _ (c.2 _ q).1).2⟩)]
    rcases h.1.1.2.2 _ _ v (b.2 _ q).1 with p|p|p
    · exact (bad ⟨_,q,.inl p⟩).elim
    · exact (bad ⟨_,q,.inr p⟩).elim
    exact p
  exact ⟨_,w,fun _ s => (z ⟨_,s⟩).elim⟩

theorem scaleLadder.smallSet (h : scaleLadder V p ρ κ f) (v : levels V κ H)
    (w : V.mem α ρ) (b : V.AtMost B α) (s : V.sub B (V.app H κ)) :
    V.mem B (V.app H κ) := by
  obtain ⟨_,q⟩ := V.relate B ρ (push f (V.env H))
    (fun u => ∃ j Y, V.atPair (u 2) (u 1) j ∧ V.atPair (u 3) j Y ∧ V.mem (u 0) Y)
    (by sets16410)
  change V.Rel B ρ _ (fun x i => ∃ j Y, V.atPair f i j ∧ V.atPair H j Y ∧ V.mem x Y) at q
  obtain ⟨g',m,a⟩ := select q (by
    intro x t
    obtain ⟨j,k,l⟩ := (v.2 _ (at_top _ _) _).mp (s _ t)
    obtain ⟨i,u,d⟩ := h.cofinal _ k
    have e := h.graph.2 _ u
    exact ⟨_,u,_,_,e.2,(v.1.choose_spec.2 _ (below_top e.1)).2,
      (v.2 _ (below_top e.1) _).mpr ⟨_,d,l⟩⟩)
  obtain ⟨β,t,r⟩ := regularSmallImage h.length w b m
  refine (v.2 _ (at_top _ _) _).mpr ⟨_,(h.graph.2 _ t).1,?_⟩
  intro x z
  obtain ⟨j,Y,e,u,y⟩ := a _ z
  rw [← map_at v.1.choose_spec u,← map_at h.graph e] at y
  exact v.mono h.height (below_top (h.graph.2 _ t).1) (h.increasing _ _ (r _ z) t) _ y

end IU13B2.Dyadic.InternalTree.Loom
