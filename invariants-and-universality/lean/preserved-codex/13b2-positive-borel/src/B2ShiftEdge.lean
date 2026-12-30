import B2ShiftBank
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

/-- Make the issuer after seeing the wider reply. Its length covers
    the whole coded reply, not just its first coordinate. -/
theorem shiftReady.issue
    (s : shiftReady G a₀ X τ W A f α κ N P Z)
    (k : V.mem κ μ) (md : V.mem μ δ) (r : V.mem y (V.app a₀.H δ))
    (o : V.Ordinal θ) (t : V.mem δ θ) :
    ∃ F ℓ R Y j', ∃ e : localMove V δ a₀.H Z κ ℓ θ R Y j' F,
      V.mem μ ℓ ∧ V.mem y (V.app a₀.H ℓ) ∧
      V.mem μ (V.app e.f κ) ∧ V.mem μ (V.app j' κ) ∧
      V.sub Z (V.app a₀.H δ) ∧ ∃ i, V.mem i κ ∧ ∀ x, V.atPair Z i x ↔ V.mem x P := by
  obtain ⟨_,_,_,_,_,_,H',i,h,_,z,iw,u,law⟩ := s
  have b := h.2.2.2.2.2.2
  obtain ⟨R',w,c,_⟩ := b.local_type law.1
  obtain ⟨F,hf⟩ := typeStage.make b.large b.stages law.1 a₀.rankMap c w
  have d₁ := b.large.1.1
  obtain ⟨a,am,aa⟩ := (b.stages.2 _ (at_top _ _) _).mp r
  have sd := inaccessible_no_last_rank b.large _ am
  have ys := (b.stages.2 _ (below_top sd) _).mpr ⟨a,at_top _ _,aa⟩
  obtain ⟨ν,dν,uν,xν⟩ : ∃ ν, V.mem ν δ ∧ (V.mem μ ν ∨ μ = ν) ∧
      V.mem y (V.app a₀.H ν) := by
    rcases d₁.2.2 _ _ md sd with e|v|v
    · exact ⟨_,sd,.inr e,ys⟩
    · exact ⟨_,sd,.inl v,ys⟩
    exact ⟨_,md,.inr rfl,b.stages.mono d₁ (below_top md) v _ ys⟩
  have kn := uν.elim (fun q => (ord_mem d₁ dν).1 _ q _ k) (fun e => e ▸ k)
  obtain ⟨ℓ,R,Y,j',e,nl,nf,nj⟩ := law.shift b.large b.stages z.small hf.small hf.trans hf.crit kn dν o t
  have w₁ := (ord_mem d₁ e.issuer.ellδ).1
  have ml := uν.elim (fun q => w₁ _ nl _ q) (fun e => e.symm ▸ nl)
  have f₁ := e.jumps hf.crit
  exact ⟨_,_,_,_,_,e,ml,b.stages.mono d₁ (below_top e.issuer.ellδ) nl _ xν,
    f₁.2.1 _ ml,(f₁.2.2.2 _ hf.crit _ ml).mp (f₁.2.1 _ ml),z.small,i,
    (ord_mem d₁ law.1).1 _ law.2.1 _ iw,u⟩

end IU13B2.Dyadic.InternalTree.Loom
