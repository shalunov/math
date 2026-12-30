import B2PolicyMovesDirectory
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


variable {g₀ M₀ : V.obj} {r₀' : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H η)}
theorem returnFrame.enlargeAfter (r : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (z : Inaccessible V ℓ) (u : V.mem ℓ w) (d : V.mem w δ) :
    ∃ χ σ, ∃ t : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H σ),
      V.mem w χ ∧ Inaccessible V χ ∧ V.mem χ σ ∧ Inaccessible V σ ∧ V.mem σ δ ∧
      fixedSlice t r₀' ∧ (Inaccessible V w →
        nestedPair V (V.app a₀.H σ) t.T a₀.H ℓ χ η μ w δ) := by
  have v := a₀.levelsOk
  have g := r₀'.issuer
  obtain ⟨χ,mc,cd,cs,_⟩ := a₀.highCover l d
  obtain ⟨σ,cs',sd,big,_⟩ := a₀.highCover l cd
  have b := cs.1.1.1 _ mc _ u
  have k := cs.1.1.1 _ b _ g.kell
  have es := big.1.1.1 _ cs' _ (cs.1.1.1 _ b _ r.beyond)
  have q : V.mem (V.app a₀.H η) (V.app a₀.H σ) :=
    (v.2 _ (below_top sd) _).mpr ⟨_,es,fun _ h => h⟩
  obtain ⟨t,cut⟩ := r₀'.enlarge q (column_level v sd) (v.trans l.1.1.1 (below_top sd))
  refine ⟨χ,σ,t,mc,cs,cs',big,sd,cut,?_⟩
  intro lg
  have offers := (r.mounted.expand cut).directory l g.θo g.δθ _ big sd k cs' r.reads z
  have b₀ := v.ordinals l.1.1.1 (below_top sd) _ cs'
  have hit := t.step.ordinal_sub_image t.before t.after b₀ cs.1.1 _ mc
  obtain ⟨H',v'⟩ := v.restrict l.1.1.1 sd
  have e := v.agree v' l.1.1.1 (below_top sd) (at_top _ _)
  have a := big.1.1.1 _ cs' _ k
  have ex := t.inaccessibleExact v' big e a z
  have cl := t.sequenceClosed v' big e a ex
  have old := t.matchedAt r.large r.beyond cs b big cs' sd ex cl r.before mc lg
    (offers _ hit (lg.1.1.1 _ u _ r.mounted.late) lg)
  exact t.nestedAt r.large r.beyond cs b big cs' sd r.before mc lg old

end IU13B2.Dyadic.InternalTree.Loom
