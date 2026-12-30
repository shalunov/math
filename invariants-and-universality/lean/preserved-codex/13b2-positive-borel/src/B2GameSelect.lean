import B2GameInk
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}
variable {C₁ O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}
variable {L₀ L₁ D₀ D₁ E₀ W₀ R₀ J₂ L₂ D₂ : V.obj}

def legalInk (V : ZFCModel.{0}) (X N L R J : V.obj) (p : Prop) :=
  (∀ b, V.mem b X → ∃ c, V.mem c X ∧ V.atPair J b c) ∧
    ∀ b c, V.mem b X → V.mem c X → V.atPair J b c → nextInk V N L R b c p

theorem legalInk.policy {p : Prop} (g : legalInk V X N L R J p) :
    ∃ D, V.Map D X X ∧ ∀ b c, V.mem b X → V.atPair D b c →
      V.atPair J b c ∧ nextInk V N L R b c p := by
  obtain ⟨_,r⟩ := V.relate X X (V.env J) (fun q => V.atPair (q 2) (q 0) (q 1)) (by sets16410)
  change V.Rel X X _ (V.atPair J) at r
  obtain ⟨D,m,v⟩ := select r g.1
  refine ⟨D,m,?_⟩
  intro b c h l
  rw [← map_at m l]
  exact ⟨v _ h,g.2 _ _ h (m.2 _ h).1 (v _ h)⟩

def bitHistory (V : ZFCModel.{0}) (X J₀ J₁ N L R a x y U : V.obj) :=
  V.Map U V.omega X ∧ V.atPair U V.empty a ∧
    ∀ n, V.mem n V.omega → recordsAt V N L R x y U n ∧
      ((V.mem n x ∧ V.atPair J₁ (V.app U n) (V.app U (V.succ n))) ∨
        (¬V.mem n x ∧ V.atPair J₀ (V.app U n) (V.app U (V.succ n))))

theorem legalInk.machine (a₀ : V.mem a X) (h : V.app N a = V.empty)
    (n : V.Map N X V.omega) (l : V.Map L X (C V)) (r : V.Map R X (C V))
    (g : legalInk V X N L R J₀ False) (u : legalInk V X N L R J₁ True) :
    ∃ D₀ D₁ B, playMachine V X a D₀ D₁ ∧
      ∀ x y U, gamePath V X a D₀ D₁ x U → playRead V true U B y →
        bitHistory V X J₀ J₁ N L R a x y U := by
  obtain ⟨B,t⟩ := roundInk.build n l r
  obtain ⟨D₀,p,v⟩ := g.policy
  obtain ⟨D₁,q,w⟩ := u.policy
  refine ⟨D₀,D₁,B,⟨a₀,p,q⟩,?_⟩
  intro x y U m b
  have f := t.read h m b (fun _ _ s e => (v _ _ s e).2) (fun _ _ s e => (w _ _ s e).2)
  refine ⟨m.1,m.2.1,?_⟩
  intro i s
  refine ⟨f _ s,?_⟩
  have j := m.1.2 _ s
  rcases m.2.2 _ s _ _ j.2 (m.1.2 _ (V.laws.infinity.1.2 _ s)).2 with ⟨c,d⟩|⟨c,d⟩
  · exact .inl ⟨c,(w _ _ j.1 d).1⟩
  exact .inr ⟨c,(v _ _ j.1 d).1⟩

end IU13B2.Dyadic.InternalTree.Loom
