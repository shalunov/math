import B2FullMarkEnumeration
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


theorem fullAddresses.covers (c : fullAddresses a₀ ℓ)
    (h : Inaccessible V δ) (ld : V.mem ℓ δ) (tl : V.mem τ ℓ) :
    columnCover V a₀.H a₀.ρ τ ℓ :=
  ⟨tl,fun _ p => c _ (a₀.levelsOk.mono h.1.1 (below_top ld) tl _ p)⟩

theorem fullAddresses.strength (c : fullAddresses a₀ ℓ) (l : Inaccessible V ℓ)
    (s : typeStage V δ a₀.H H a₀.ρ κ A T)
    (w : jointMark V δ a₀.H H a₀.ρ Z)
    (r : localMove V δ a₀.H Z κ ℓ θ R Y j A) :
    V.sub (V.app a₀.H ℓ) r.T := by
  have a := r.issuer
  have v := a₀.levelsOk
  intro x p
  obtain ⟨τ,t,d⟩ := (v.2 _ (below_top a.ellδ) _).mp p
  have u := inaccessible_no_last_rank l _ t
  obtain ⟨_,_,m,_⟩ := s.factor_range w a₀.rankMap r (c.covers a.h a.ellδ u)
  have y := a.h.1.1.1 _ a.ellδ _ u
  exact (m _ ((v.2 _ (below_top y) _).mpr ⟨τ,at_top _ _,d⟩)).1

theorem actualAlphabet.highCover (a : actualAlphabet V δ)
    (l : Woodin V δ) (y : V.mem η δ) :
    ∃ ℓ, V.mem η ℓ ∧ V.mem ℓ δ ∧ Inaccessible V ℓ ∧ fullAddresses a ℓ := by
  obtain ⟨ℓ,q,b,u,v,r⟩ := woodin_strong_above l a.levelsOk
    (enum_subset l.1 a.levelsOk a.rankMap) y
  have h := r.critical l.1 a.levelsOk u v b
  exact ⟨ℓ,q,b,h,a.addresses l.1 h b r⟩

theorem returnMark.strongAt (p : returnMark a₀ Q m κ μ N Z F)
    (u : V.mem F A) (r : localMove V δ a₀.H Z κ ℓ θ R Y j A)
    (h : Inaccessible V ℓ) (c : fullAddresses a₀ ℓ) : V.sub (V.app a₀.H ℓ) r.T := by
  obtain ⟨_,_,w,s⟩ := p.stage
  exact c.strength h (s.promote r.issuer.ax r.before u) w r

end IU13B2.Dyadic.InternalTree.Loom
