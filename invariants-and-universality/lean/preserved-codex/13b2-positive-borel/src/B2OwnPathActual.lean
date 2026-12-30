import B2OwnPathRecord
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

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

theorem turnState.inputBit (s : turnState V) (q : V.sub s.x s.n) (bit : Prop) :
    ∃ x, inkStep V s.n s.x x ∧ (V.mem s.n x ↔ bit) := by
  obtain ⟨b,c⟩ := inkStep.moves q
  by_cases h : bit
  · exact ⟨_,c,fun _ => h,fun _ => (V.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  exact ⟨_,b,fun p => (no_self_at _ (q _ p)).elim,fun p => (h p).elim⟩

theorem arenaSetup.step (r : arenaSetup a₂ D i J K F A f)
    (h : turnState.live a₂ D J s₂) (bit : Prop) :
    ∃ s₃ b, turnState.live a₂ D J s₃ ∧ turnLink a₂ D f s₂ s₃ b ∧ (V.mem s₂.n s₃.x ↔ bit) := by
  unfold turnState.live at h
  obtain ⟨m,ν,p,l,v,N,m₀,u,t,z,lw,B,k,g,w,w',e,E,X₂,j₂,μ,Y,a⟩ := h.chooseStep r
  obtain ⟨x,b,hit⟩ := s₂.inputBit h.state.first bit
  obtain ⟨y,c,ok,tr⟩ := a.result h r m₀ t lw u b
  exact ⟨⟨X₂,j₂,V.app E ν,V.succ s₂.n,x,y,_,_,_⟩,⟨p,e,E,w,w',B,k,g,l⟩,
    ok,⟨rfl,b,c,rfl,lw,z,a.height,a.low,⟨m,a.mark⟩,a.back,a.held.odd,a.path,tr⟩,hit⟩

theorem arenaSetup.startLive (r : arenaSetup a₂ D i J K F A f) :
    turnState.live a₂ D J (turnState.start a₂ D i) :=
  r.empty

theorem turnLink.entries (u : turnLink a₂ D f s₂ s₃ b₂) (a : turnState.live a₂ D J s₂) :
    V.app s₃.R s₂.n = b₂.row ∧ ∀ p, V.mem p s₂.n → V.app s₃.R p = V.app s₂.R p := by
  rw [u.foot]
  exact (historyRow.grow (pathNow.rows a) b₂.row).2

theorem turnLink.rise (u : turnLink a₂ D f s₂ s₃ b₂) (v : turnLink a₂ D f s₃ s₄ b₃)
    (a : turnState.live a₂ D J s₂) (b : turnState.live a₂ D J s₃) : V.mem b₂.t b₃.w := by
  have i : V.mem s₂.n s₃.n := u.time.symm ▸ at_top V s₂.n
  obtain ⟨_,_,_,_,_,_,_,e,_,_,_,h⟩ := pathNow.prior b _ i
  obtain ⟨_,_,_,z,_⟩ := historyRow.inj (((u.entries a).1).symm.trans e)
  exact z.symm ▸ h.above v.first v.low

end IU13B2.Dyadic.InternalTree.Loom
