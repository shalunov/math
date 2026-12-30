import B2FactorLiftGraph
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


variable {g₀ g₁ g₂ C C' P' p' h₀ h₁ N₁ N₂ E₀ F₀ S₀ : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

def namesAt (V : ZFCModel.{0}) (X p t₀ a D i h : V.obj) :=
  V.Map h D X ∧ ∃ w y, w = V.ordered h a ∧ V.atPair p w y ∧ V.atPair t₀ i y

def tupleSeed (V : ZFCModel.{0}) (X I K f p t₀ n : V.obj) :=
  ∃ a D, V.mem a I ∧ V.sub D K ∧ (∃ z, V.atPair f D z ∧ V.mem a z) ∧
    ∀ i, V.mem i n → ∃ h, namesAt V X p t₀ a D i h

include c₀ in
theorem fiberModel.pack (l : fiberIndex V I K f a D) (m : V.Map t₀ C' T) (sub : V.sub n C')
    (h : ∀ i, V.mem i n → ∃ g, V.Map g D X ∧ fiberValue V p g a = V.app t₀ i) :
    tupleSeed V X I K f p t₀ n := by
  refine ⟨a,D,l.label,l.sub,⟨_,(c₀.base.arrow.1.2 _ (c₀.lowSubset l.sub)).2,l.hit⟩,?_⟩
  intro i z
  obtain ⟨g,g₀,b⟩ := h _ z
  refine ⟨g,g₀,_,_,rfl,(c₀.map.2 _ (c₀.rep l g₀)).2,?_⟩
  change V.atPair t₀ i (fiberValue V p g a)
  rw [b]
  exact (m.2 _ (sub _ z)).2

include c₀ in
theorem fiberModel.packStep (m : V.Map t₀ C' T) (sub : V.sub (V.succ n) C')
    (d : tupleSeed V X I K f p t₀ n) : tupleSeed V X I K f p t₀ (V.succ n) := by
  obtain ⟨a,D,l,s',⟨z,r,v⟩,w⟩ := d
  have e : fiberIndex V I K f a D := ⟨l,s',by rwa [map_at c₀.base.arrow.1 r]⟩
  obtain ⟨b,C,g,k,h,y⟩ := c₀.pull (m.2 _ (sub _ (at_top _ n))).1
  obtain ⟨u,L,i,j,s₁,x₁,y₁⟩ := c₀.joint e k
  apply c₀.pack s₁ m sub
  intro t₀₁ t₀₂
  rcases (V.mem_succ _ _).mp t₀₂ with o|rfl
  · obtain ⟨q,q₁,v,u₁,rfl,c,d⟩ := w _ o
    obtain ⟨j',p₀,z₁⟩ := actual_seed_pull_function x₁.1 q₁
    exact ⟨_,p₀,(c₀.reindex s₁ e x₁ p₀ q₁ (fun _ r =>
      seed_pull_function_read x₁.1 q₁ p₀ z₁ r)).trans ((map_at c₀.map c).trans (map_at m d).symm)⟩
  obtain ⟨j',p₀,z₁⟩ := actual_seed_pull_function y₁.1 h
  exact ⟨_,p₀,(c₀.reindex s₁ k y₁ p₀ h (fun _ r =>
    seed_pull_function_read y₁.1 h p₀ z₁ r)).trans y⟩

include c₀ in
theorem fiberModel.packAll (m : V.Map t₀ n T) (nw : V.mem n V.omega) :
    tupleSeed V X I K f p t₀ n := by
  have h : ∀ j, V.mem j V.omega → V.sub j n → tupleSeed V X I K f p t₀ j := by
    refine V.induct (push n (push X (push I (push K (push f (push p (V.env t₀)))))))
      (fun s => V.sub (s 0) (s 1) → tupleSeed V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0))
      (by unfold tupleSeed namesAt; sets16410) ?_ ?_
    · intro _
      have z := c₀.emptyIndex
      exact ⟨_,_,z.label,z.sub,⟨_,(c₀.base.arrow.1.2 _ c₀.base.small).2,z.hit⟩,
        fun _ u => (V.laws.empty_spec _ u).elim⟩
    intro i _ prev sub
    exact c₀.packStep m sub (prev (fun _ x => sub _ (below_top x)))
  exact h _ nw (fun _ x => x)

end IU13B2.Dyadic.InternalTree.Loom
