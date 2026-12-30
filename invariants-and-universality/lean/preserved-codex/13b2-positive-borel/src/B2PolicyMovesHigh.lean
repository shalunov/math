import B2UpperRowsOpening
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


theorem actualAlphabet.highRank (a : actualAlphabet V δ) (l : Woodin V δ)
    (x₀ : V.mem U (V.app a.H δ)) (x₁ : V.mem ν δ) :
    ∃ η, Inaccessible V η ∧ V.mem η δ ∧ V.mem ν η ∧ V.mem U (V.app a.H η) ∧
      fullAddresses a η := by
  have v := a.levelsOk
  have nu := v.ordinals l.1.1.1 (at_top _ _) _ x₁
  obtain ⟨ρ,r,lo⟩ := (v.2 _ (at_top _ _) _).mp (rank_pair_mem l.1 v x₀ nu)
  obtain ⟨η,s,e,h,f⟩ := a.highCover l r
  have t := v.mono l.1.1.1 (below_top e) s
  have b := ordinal_in_actual_rank l.1.1.1 v (below_top e) (ord_mem l.1.1.1 x₁)
    (t _ (lo _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))))
  exact ⟨η,h,e,b,t _ (lo _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))),f⟩

/-- A letter records the earlier-width filter at its designated address.
    There is no condition on a later issuer, raised carrier or reply. -/
structure markedLetter (G : SharpEMDecoder V) (a : actualAlphabet V δ)
    (d c X τ W A j K f n u v m κ p N U Z : V.obj) : Prop where
  tag : moveTag V m κ p n v N
  upper : V.atPair K (V.ordered f m) j
  record : freshRecord G a d c X τ W A f n u v j κ N
  mark : shiftReady G a X τ W A f j κ N U Z

end IU13B2.Dyadic.InternalTree.Loom
