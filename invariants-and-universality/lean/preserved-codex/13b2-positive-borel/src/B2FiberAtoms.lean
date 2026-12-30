import B2FiberRows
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
theorem fiberModel.event (i : fiberIndex V I K f a D) (j₀ : fiberIndex V I K f b C)
    (m : V.Map g₀ D X) (n : V.Map g₁ C X) :
    ∃ R, V.mem R A ∧
      (V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ b) ↔ V.atPair (V.app f R) a b) ∧
      ∀ x y, V.mem x D → V.mem y C → (V.atPair R x y ↔ V.mem (V.app g₀ x) (V.app g₁ y)) := by
  obtain ⟨R,s',t⟩ := actual_short_binary_test c₀.base.product
    (f:=g₀) (g:=g₁) ⟨i.sub,LevyGraph.of_map m⟩ ⟨j₀.sub,LevyGraph.of_map n⟩ false
  have u : V.mem R A := by
    rw [c₀.first]
    exact rank_subset_mem c₀.col (c₀.first ▸ c₀.base.pairs) s'
  refine ⟨_,u,c₀.binary i j₀ m n s' t,?_⟩
  intro x y l k
  refine (t _).trans ⟨?_,fun v => ⟨_,_,_,_,(m.2 _ l).2,(n.2 _ k).2,rfl,v⟩⟩
  rintro ⟨_,_,_,_,x',y',e,h⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  rw [map_at m x',map_at n y']
  exact h

include c₀ in
theorem fiberModel.diagonal (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X)
    (z : V.sub U D)
    (u : ∀ x, V.mem x D → (V.mem x U ↔ V.mem (V.app g₀ x) (V.app g₁ x))) :
    V.mem (fiberValue V p g₀ a) (fiberValue V p g₁ a) ↔ V.mem a (V.app f U) := by
  obtain ⟨R,t,b,k⟩ := c₀.event i i m n
  have rule : relativeTicket V (fun _ s => ∀ x, V.mem x (s 0) →
      (V.atPair (s 1) x x ↔ V.mem x (s 2))) := by
    apply relativeTicket.inside
    exact (relativeTicket.atPair _ _ _ _).iff (relativeTicket.mem _ _ _)
  have o := c₀.base
  have e := (innerEmbedding.ofFull o.arrow o.source o.target).read rule
    (push D (push R (V.env U))) (by
      rintro (_|_|l)
      · exact c₀.lowSubset i.sub
      · exact t
      exact c₀.lowSubset (fun _ l => i.sub _ (z _ l)))
  exact b.trans (e.mp (fun x l => (k _ _ l l).trans (u _ l).symm) _ i.hit)


end IU13B2.Dyadic.InternalTree.Loom
