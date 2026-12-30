import B2OwnPathRequest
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {p₂ k₂ u₂ v₂ N₂ m₂ B₂ R₄ H₂ g₁ g₂ j₂ C₂ E₂ W₂ W₃ : V.obj}

theorem pathNow.pick (h : pathNow a₂ D J X j θ n x y M₁ J₁ R)
    (s₁ : arenaSetup a₂ D i J K F A f) :
    ∃ m ν p l v N, V.mem m (V.app j (V.app a₀.H δ)) ∧
      policyIssue V (V.app j f) n x y M₁ J₁ m ∧ moveTag V m ν p l v N ∧ V.mem θ ν ∧
      (V.mem m (V.app j a₂.S₁) ∨ parentHit a₂ D X j θ n x y R m p l) := by
  obtain ⟨m,p₀,q,c,μ,s,r⟩ := s₁.proposal h.cut.path h.state
  obtain ⟨ν,p,l,v,N,t,o,z⟩ := legalLetter.history.mp c
  have l₁ := (s₁.bounds h.cut.path).2
  have y₀ := l₁.2 ν _ o (t ▸ p₀)
  rw [← t,map_at l₁.1 s] at y₀
  refine ⟨m,ν,p,l,v,N,p₀,q,t,?_,z.imp And.left (fun b => h.fromParent b t)⟩
  rcases omega_split h.state.time with e|⟨k,l',e⟩
  · rcases z with z|z
    · exact h.openingBound s₁ e z.1 t
    exact (V.laws.empty_spec _ (e ▸ z.1)).elim
  rw [←h.last.2 k l' e,←y₀]
  exact (upToNow.exact h.state.issues l₁.1 h.state.time).mp r k l' e

theorem recordAdd.keep (h : V.Map M₁ n P) (w : V.mem m P) (l : V.mem p n) :
    V.app (recordAdd V M₁ n m) p = V.app M₁ p :=
  map_at (recordAdd.map h w) ((V.adjoin_iff _ _ _).mpr (.inl (h.2 _ l).2))

theorem historyRow.grow (t : ∃ U, V.Map R n U) (v : V.obj) :
    (∃ U, V.Map (recordAdd V R n v) (V.succ n) U) ∧ V.app (recordAdd V R n v) n = v ∧
      ∀ p, V.mem p n → V.app (recordAdd V R n v) p = V.app R p := by
  obtain ⟨U,h⟩ := t
  have m := fixedMapUp (show V.sub U (V.adjoin U v) from fun _ w =>
    (V.adjoin_iff _ _ _).mpr (.inl w)) h
  have u : V.mem v (V.adjoin U v) := (V.adjoin_iff _ _ _).mpr (.inr rfl)
  exact ⟨⟨_,recordAdd.map m u⟩,recordAdd.last m u,fun _ w => recordAdd.keep m u w⟩

end IU13B2.Dyadic.InternalTree.Loom
