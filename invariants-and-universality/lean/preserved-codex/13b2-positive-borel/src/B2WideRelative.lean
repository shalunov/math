import B2WideRanges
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



theorem stageLevel.countable (p : stageLevel V X α D)
    (r : stageRegular V X α) (o : V.Ordinal α) (w : V.mem V.omega α)
    (a : V.isTrans X) (u : V.mem α X) (d : V.mem D X)
    (c : chartSmall V X) : chartSmall V D := by
  intro B m l
  have b := c B m (fun _ z => a _ d _ (l _ z))
  obtain ⟨_,_,Y,_,H,_,rfl,h,e⟩ := p
  have q := h.2 _ (at_top _ α) _ (pair_domain h.1 e).2 e
  apply (q _ b).mpr
  by_cases t : ∃ y, V.mem y B
  · obtain ⟨R,z⟩ := V.relate B α (V.env H)
      (fun s => ∃ X, V.atPair (s 2) (s 1) X ∧ V.sub (s 0) X) (by sets16410)
    change V.Rel B α R (fun x i => ∃ Y, V.atPair H i Y ∧ V.sub x Y) at z
    obtain ⟨f,j,y⟩ := select z (by
      intro x v
      obtain ⟨i,k,Z,_,o',l'⟩ := (q _ (a _ b _ v)).mp (l _ v)
      exact ⟨i,k,Z,o',l'⟩)
    obtain ⟨s',s₁,s₂⟩ := V.onto_of_small m t
    obtain ⟨g',g₁,g₂⟩ := actual_seed_pull_function s₁ j
    have gx := c.map (V.refl_bound _) (a _ (a _ u _ w)) g₁ (a _ u)
    obtain ⟨k,v,n⟩ := r.bounded o w gx g₁
    have t' := h.1.2 _ (below_top v)
    refine ⟨_,v,_,t'.1,t'.2,?_⟩
    intro x s
    obtain ⟨i,iw,rfl⟩ := s₂ _ s
    obtain ⟨Z,p',l'⟩ := y _ s
    have k₁ := n _ iw
    rw [seed_pull_function_read s₁ j g₁ g₂ iw] at k₁
    exact (h.2 _ (below_top v) _ t'.1 t'.2 _ (a _ b _ s)).mpr
      ⟨_,k₁,Z,(pair_domain h.1 p').2,p',l'⟩
  have t' := h.1.2 _ (below_top w)
  exact ⟨_,w,_,t'.1,t'.2,fun _ y => (t ⟨_,y⟩).elim⟩

end IU13B2.Dyadic.InternalTree.Loom
