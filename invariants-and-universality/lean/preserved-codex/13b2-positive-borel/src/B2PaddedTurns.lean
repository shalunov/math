import B2PaddedMaps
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

structure paddedTurns (V : ZFCModel.{0}) (Δ J D₀ E₀ E₁ R₀ P T J₁ z f A₁ B d : V.obj) : Prop where
  saved : ∃ Ω, V.Map A₁ V.omega Ω
  words : ∃ Ω, V.Map B V.omega Ω
  lengths : V.Map d V.omega V.omega
  start : V.app A₁ V.empty = z
  step : ∀ i, V.mem i V.omega →
    finiteRun V (V.app (V.app R₀ (V.succ i)) P) (V.app (V.app R₀ (V.succ i)) T)
      (V.app (V.app R₀ (V.succ i)) J₁) (V.app (V.app R₀ (V.succ i)) f)
      (V.app (V.app E₁ i) (V.app A₁ i)) (V.app A₁ (V.succ i))
  extend : ∀ i j, V.mem i V.omega → V.mem i Δ → issuedFrom V J D₀ i j → V.mem j Δ →
    V.mem (V.app d j) (V.app d i) ∧ V.sub (V.app (V.app E₀ i) (V.app B j)) (V.app B i)

theorem paddedTurns.combine (u : paddedTurns V Δ J D₀ E₀ E₁ R₀ P T J₁ z f A₁ B d)
    (s : paddedLinks V Δ Z J L₀ L₁ D₀ E₀ E₁ W₀ W₁ U U₁ Ω)
    (p : roundClock V Δ Z J)
    (t : activeStages V Δ J X)
    (a : spliced V Z J D D₀ Z) (c : spliced V Z J E E₀ E₁) (r : spliced V Z J R R₀ R₁) :
    ∃ A' B' d', localTurns V D E R P T J₁ z f X A' B' d' ∧
      ∀ i, V.mem i V.omega → V.mem i Δ → V.app B' (V.app J i) = V.app B i ∧
        V.app d' (V.app J i) = V.app d i := by
  obtain ⟨_,m⟩ := u.saved
  obtain ⟨_,y⟩ := u.words
  obtain ⟨A',l,v⟩ := p.zip m m (fun _ _ _ => rfl)
  obtain ⟨B',b,b'⟩ := t.keep p y
  obtain ⟨d',e,g⟩ := p.zip u.lengths u.lengths (fun _ _ _ => rfl)
  have h := t.clear p V.laws.infinity.1.1
  rw [p.start] at h
  refine ⟨A',B',d',⟨⟨_,l⟩,⟨_,b⟩,e,(v.start p).trans u.start,h,?_,?_⟩,
    fun _ i q => ⟨b' _ i q,(g _ i).2⟩⟩
  · intro k w off
    obtain ⟨i,z,⟨rfl,q⟩|rfl⟩ := p.split w
    · rw [← p.issue _ z q] at off
      exact (off ((t.atMark p z).mpr q)).elim
    rw [(a _ z).2,r.next p z,(c _ z).2,(v _ z).1,v.next p z]
    exact ⟨t.clear p z,u.step _ z⟩
  intro k w on
  obtain ⟨i,z,⟨rfl,q⟩|rfl⟩ := p.split w
  · obtain ⟨j,x,_⟩ := (s.outward _ z q).2
    have jw := V.omega_ord.1 _ z _ x.1
    rw [(a _ z).1,x.2] at on ⊢
    have b₀ := (t.atMark p jw).mp on
    rw [← p.issue _ z q,(g _ jw).2,(g _ z).2,(c _ z).1,b' _ jw b₀,b' _ z q]
    exact u.extend _ _ z q x b₀
  rw [(a _ z).2] at on
  exact (t.clear p z on).elim

end IU13B2.Dyadic.InternalTree.Loom
