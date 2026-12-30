import B2SubtreeOuter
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


theorem shiftMount.expand {r : localMove V δ a₀.H Z κ ℓ θ R Y j A}
    {a : localMove V δ a₀.H Z κ ℓ θ R Y j B}
    (q : shiftMount a₀ Q m κ μ N Z θ A ℓ R Y j F r) (u : fixedSlice a r) :
    shiftMount a₀ Q m κ μ N Z θ B ℓ R Y j F a := by
  exact ⟨a.before _ u.inside _ q.source,q.absent,q.present,q.late,
    (u.acts _ q.source) ▸ q.shadow,q.code,q.old⟩

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
variable (l : Woodin V δ) (symbol : entrySymbol G c)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (o : V.Ordinal θ) (dt : V.mem δ θ)
    (pr : ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy)
    (st : savedOpening G a₀ d c X τ W A₀ j i K L Q θ m κ N β μ Y Z II JJ)

include h l symbol d₀ o dt pr st in
theorem firstBook.wider
    {Y₁' f'₀ : V.obj} (r : localMove V δ a₀.H Z κ ℓ θ R Y₁' f (V.app a₀.H η))
    (s : localMove V δ a₀.H Z' κ' ℓ' θ R' Y' f'₀ (V.app a₀.H η))
    (a : Inaccessible V η) (e : V.mem η δ) (w : V.mem ℓ' η) :
    ∃ ρ, Inaccessible V ρ ∧ V.mem ρ δ ∧ V.mem η ρ ∧
      ∃ t : localMove V δ a₀.H Z κ ℓ θ R Y₁' f (V.app a₀.H ρ),
        subtreeCarried r s (V.app a₀.H ρ) t := by
  have v := a₀.levelsOk
  have y := l.1.1.1
  obtain ⟨σ,ls,sd,hs,ax,_⟩ := h.rankAfter l symbol d₀ o dt pr st r.issuer.ax e
  obtain ⟨s',p⟩ := s.enlarge ax (column_level v sd) (v.trans y (below_top sd))
  obtain ⟨ρ,lg,rd,sr,tx,_⟩ := h.rankAfter l symbol d₀ o dt pr st s'.small sd
  have bx : V.mem (V.app a₀.H σ) (V.app a₀.H ρ) :=
    (v.2 _ (below_top rd) _).mpr ⟨_,sr,fun _ u => u⟩
  obtain ⟨t,z⟩ := r.enlarge (v.trans y (below_top rd) _ bx _ ax)
    (column_level v rd) (v.trans y (below_top rd))
  obtain ⟨U,u⟩ := v.restrict y e
  obtain ⟨D,d⟩ := v.restrict y sd
  obtain ⟨P,q⟩ := v.restrict y rd
  have b : innerGround V (V.app a₀.H σ) := by
    rw [v.agree d y (below_top sd) (at_top _ _)]
    exact innerGround.rank ls d
  exact ⟨ρ,lg,rd,lg.1.1.1 _ sr _ hs,t,z.carryTwo p a u
    (v.agree u y (below_top e) (at_top _ _)) w b lg q
    (v.agree q y (below_top rd) (at_top _ _)) bx tx⟩

end IU13B2.Dyadic.InternalTree.Loom
