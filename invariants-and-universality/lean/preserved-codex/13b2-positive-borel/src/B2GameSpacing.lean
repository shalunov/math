import B2GameWindows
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

theorem doubleClock.schedule (c : doubleClock V Z)
    (w : V.Map d V.omega V.omega)
    (s : ∀ n, V.mem n V.omega → V.app d n = V.empty ∨
      ∃ j, V.mem j n ∧ V.app d n = V.succ (V.app d j)) :
    ∃ D, spacedWords V D ∧ ∀ i, V.mem i V.omega →
      V.app D (V.app Z i) = V.empty ∧ V.app D (V.succ (V.app Z i)) = V.app d i ∧
      ∀ j, V.mem j i → V.mem (V.succ (V.succ (V.app Z j))) (V.succ (V.app Z i)) := by
  obtain ⟨_,p⟩ := V.relate V.omega V.omega (V.env V.empty) (fun q => q 1 = q 2) (by sets16410)
  obtain ⟨f,l,a⟩ := select p (fun _ _ => ⟨_,V.laws.infinity.1.1,rfl⟩)
  change ∀ i, V.mem i V.omega → V.app f i = V.empty at a
  obtain ⟨D,m,e⟩ := c.weave l w
  have t i (u : V.mem i V.omega) j (v : V.mem j i) :=
    pairTick (c.map.2 _ u).1 (c.before _ u _ v)
  refine ⟨D,⟨m,?_⟩,fun i b => ⟨((e _ b).1.trans (a _ b)),(e _ b).2,t i b⟩⟩
  intro k y
  obtain ⟨i,b,rfl|rfl⟩ := c.cover _ y
  · exact .inl ((e _ b).1.trans (a _ b))
  rw [(e _ b).2]
  rcases s _ b with r|⟨j,v,q⟩
  · exact .inl r
  refine .inr ⟨_,t _ b _ v,?_⟩
  rwa [(e _ (V.omega_ord.1 _ b _ v)).2]

end IU13B2.Dyadic.InternalTree.Loom
