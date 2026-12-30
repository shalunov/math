import B2FiberClosed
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


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

include c₀ in
theorem fiberModel.emptyIndex : fiberIndex V I K f V.empty K :=
  c₀.allRows ((c₀.labels _).mpr ⟨⟨_,V.laws.infinity.1.1,LevyGraph.of_map (blankWord V ℓ)⟩,
    fun _ _ _ z => (V.laws.empty_spec _ z).elim⟩)

include c₀ in
theorem fiberModel.extract {L₀ : V.obj → Prop} (i : fiberIndex V I K f a D)
    (t : fiberHit V f a D L₀) : ∃ x, V.mem x D ∧ L₀ x := by
  obtain ⟨R,s',k,d⟩ := t
  have o := c₀.base
  have test : relativeTicket V (fun _ s => ∃ x, V.mem x (s 0) ∧ x = x) :=
    relativeTicket.hit _ (relativeTicket.eq _ _ _)
  have m := c₀.lowSubset (D:=R) (fun _ a => i.sub _ (s' _ a))
  have h := (innerEmbedding.ofFull o.arrow o.source o.target).read test (V.env R) (fun _ => m)
  obtain ⟨x,r,_⟩ := h.mpr ⟨_,k,rfl⟩
  exact ⟨_,s' _ r,(d _ (s' _ r)).mp r⟩

def fiberConstants (V : ZFCModel.{0}) (X T K p j : V.obj) :=
  V.Map j X T ∧ ∀ x, V.mem x X → ∃ g, V.Map g K X ∧
    (∀ i, V.mem i K → V.app g i = x) ∧ fiberValue V p g V.empty = V.app j x

include c₀ in
theorem fiberModel.constants : ∃ j, fiberConstants V X T K p j := by
  obtain ⟨R,r⟩ := V.relate X T (push K (push X (push V.empty (V.env p)))) (fun s =>
    ∃ g, V.Map g (s 2) (s 3) ∧ (∀ i, V.mem i (s 2) → V.atPair g i (s 0)) ∧
      ∃ w, w = V.ordered g (s 4) ∧ V.atPair (s 5) w (s 1)) (by sets16410)
  change V.Rel X T R (fun x y => ∃ g, V.Map g K X ∧
    (∀ i, V.mem i K → V.atPair g i x) ∧ ∃ w, w = V.ordered g V.empty ∧ V.atPair p w y) at r
  obtain ⟨j,m,c⟩ := select r (fun x a => by
    obtain ⟨g,d,t⟩ := IU1796.History.constant_graph K a
    have l := c₀.map.2 _ (c₀.rep c₀.emptyIndex d)
    exact ⟨_,l.1,g,d,fun i z => by rw [← t _ z]; exact (d.2 _ z).2,_,rfl,l.2⟩)
  refine ⟨j,m,?_⟩
  intro x a
  obtain ⟨g,d,e,_,rfl,k⟩ := c _ a
  exact ⟨_,d,fun _ w => map_at d (e _ w),map_at c₀.map k⟩


end IU13B2.Dyadic.InternalTree.Loom
