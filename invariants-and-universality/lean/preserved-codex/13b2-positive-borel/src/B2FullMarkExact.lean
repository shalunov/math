import B2FullMarkCeiling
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


def exactStrength (V : ZFCModel.{0}) (δ W ℓ T : V.obj) :=
  Inaccessible V ℓ ∧ V.mem ℓ δ ∧ V.sub (V.app W ℓ) T ∧
  (∃ y, V.mem y (V.app W (V.succ ℓ)) ∧ ¬V.mem y T) ∧
    ∀ β, V.mem β δ → (V.sub (V.app W β) T ↔ V.sub β ℓ)

theorem returnMark.exact (p : returnMark a₀ Q m κ μ N Z F)
    (u : V.mem F (V.app a₀.H η))
    (r : localMove V δ a₀.H Z κ ℓ θ R Y j (V.app a₀.H η))
    (h : Inaccessible V ℓ) (c : fullAddresses a₀ ℓ)
    (a : Inaccessible V η) (ed : V.mem η δ) (k : V.mem κ η) :
    exactStrength V δ a₀.H ℓ r.T := by
  have l := r.issuer.h
  have v := a₀.levelsOk
  have o := l.1.1
  have d := r.issuer.ellδ
  have y := p.strongAt u r h c
  obtain ⟨U,w⟩ := v.restrict o ed
  obtain ⟨x,b,n⟩ := r.ceiling w a (v.agree w o (below_top ed) (at_top _ _)) k h
  have sm := (v.2 _ (below_top (inaccessible_no_last_rank l _ d)) _).mpr
    ⟨ℓ,at_top _ _,b⟩
  refine ⟨h,d,y,⟨x,sm,n⟩,?_⟩
  intro β bd
  constructor
  · intro sub
    exact (ord_compare h.1.1 (ord_mem o bd)).resolve_right
      (fun w => n (sub _ ((v.2 _ (below_top bd) _).mpr ⟨ℓ,w,b⟩)))
  intro s z t
  obtain ⟨i,w,u⟩ := (v.2 _ (below_top bd) _).mp t
  exact y _ ((v.2 _ (below_top d) _).mpr ⟨_,s _ w,u⟩)

end IU13B2.Dyadic.InternalTree.Loom
