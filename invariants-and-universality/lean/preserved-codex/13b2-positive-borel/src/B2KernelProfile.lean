import B2KernelEnvelope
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



def profileAt (V : ZFCModel.{0}) (B j x t : V.obj) :=
  ∀ i, V.mem i t ↔ ∃ y, V.mem y B ∧ V.mem x y ∧ V.atPair j y i

theorem profileAt.graph (m : V.Map j B P) (A : V.obj) :
    ∃ f, V.Map f A (V.power P) ∧ ∀ x, V.mem x A → profileAt V B j x (V.app f x) := by
  obtain ⟨R,r⟩ := V.relate A (V.power P) (push B (V.env j)) (fun s =>
    profileAt V (s 2) (s 3) (s 0) (s 1)) (by unfold profileAt; int16410)
  change V.Rel A (V.power P) R (profileAt V B j) at r
  apply select r
  intro x _
  obtain ⟨t,c⟩ := V.cut P (push B (push j (V.env x))) (fun s =>
    ∃ y, V.mem y (s 1) ∧ V.mem (s 3) y ∧ V.atPair (s 2) y (s 0)) (by int16410)
  change ∀ i, V.mem i t ↔ V.mem i P ∧ ∃ y, V.mem y B ∧ V.mem x y ∧ V.atPair j y i at c
  refine ⟨t,(V.laws.power_spec _ _).mpr (fun _ i => ((c _).mp i).1),fun i => (c _).trans ?_⟩
  exact ⟨And.right,fun p => ⟨by obtain ⟨_,_,_,d⟩ := p; exact (pair_domain m d).2,p⟩⟩

theorem profileAt.read (m : V.Map j B P) (inj : V.InjOn j B)
    (p : profileAt V B j x t₀) (u : V.mem y B) :
    V.mem (V.app j y) t₀ ↔ V.mem x y := by
  refine (p _).trans ⟨?_,fun i => ⟨_,u,i,(m.2 _ u).2⟩⟩
  rintro ⟨z,k,l,w⟩
  exact inj _ _ k u (map_at m w) ▸ l

theorem profileAt.asym (u : V.mem x y) (v : V.mem y x) : False := by
  have l : V.mem x (V.pair x y) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  have r : V.mem y (V.pair x y) := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
  obtain ⟨z,w,k⟩ := V.laws.foundation _ (nonempty_set l)
  rcases (V.laws.pair_spec _ _ _).mp w with rfl|rfl
  · exact k _ v r
  exact k _ u l


end IU13B2.Dyadic.InternalTree.Loom
