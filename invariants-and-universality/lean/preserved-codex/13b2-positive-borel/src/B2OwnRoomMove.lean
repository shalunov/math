import B2OwnRoomCore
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

abbrev openAt (_a : issuedArena G a₀ ξ) (j J n x y M₁ J₁ : V.obj) :=
  boardCore V (V.app j (V.app a₀.H δ)) (V.app j J) n x y M₁ J₁

theorem arenaSetup.proposal (s₁ : arenaSetup a₂ D i J K F A f)
    (p : upperPath V D X j δ a₀.H) (u : openAt a₂ j J n x y M₁ J₁) :
    ∃ m, V.mem m (V.app j (V.app a₀.H δ)) ∧ policyIssue V (V.app j f) n x y M₁ J₁ m ∧
      canIssue V δ V.empty (V.app j a₂.S₁) (V.app j a₂.S₂) (V.app j a₂.d) n x y M₁ J₁ m :=
  (s₁.board p).propose (s₁.plan.image p.arrow p.source p.target).plan u

theorem arenaSetup.move (s₁ : arenaSetup a₂ D i J K F A f)
    (p : upperPath V D X j δ a₀.H) (u : openAt a₂ j J n x y M₁ J₁)
    (h : V.mem m (V.app j (V.app a₀.H δ))) (l : policyIssue V (V.app j f) n x y M₁ J₁ m)
    (v : upperPath V D Y k δ a₀.H) (e : IU13B1.Large.Elementary V X Y E)
    (g : ∀ w, V.mem w D → V.app k w = V.app E (V.app j w))
    (answer : V.atPair (V.app k a₂.Q) (V.app E m) r) (bit : inkStep V n x x₁) :
    ∃ y₁, inkStep V n y y₁ ∧
      openAt a₂ k J (V.succ n) x₁ y₁ (recordAdd V (V.app E M₁) n (V.app E m))
        (recordAdd V (V.app E J₁) n r) ∧
      finiteRun V (V.app k (V.app a₀.H δ)) (V.app k a₂.T) (V.app k a₂.E) (V.app k f)
        (V.app E (boardPoint V V.empty n x y M₁ J₁))
        (boardPoint V V.empty (V.succ n) x₁ y₁ (recordAdd V (V.app E M₁) n (V.app E m))
          (recordAdd V (V.app E J₁) n r)) := by
  have ω₀ := (p.lists s₁.data.charts).omega
  have t := s₁.plan.image p.arrow p.source p.target
  obtain ⟨z,c⟩ := u.image e p.target v.target ω₀ t.positions t.region
  have d := l.image e p.target v.target ω₀ t (s₁.board p) u h
  have mp := (e.mem_iff (p.target _ t.positions _ h) t.positions).mpr h
  rw [←g _ s₁.plan.positions] at mp c
  rw [←g _ s₁.plan.region] at c
  rw [←g _ s₁.plan.policy] at d
  have b := s₁.board v
  have rp := (sharp_ambient_ordered_mem_fields b.tr ((s₁.bounds v).1 _ answer)).2
  obtain ⟨y₁,q,b₁,r₁,_⟩ := b.advance (s₁.plan.image v.arrow v.source v.target).plan c d mp rp answer bit
  rw [z]
  exact ⟨y₁,q,b₁,r₁.finite⟩

end IU13B2.Dyadic.InternalTree.Loom
