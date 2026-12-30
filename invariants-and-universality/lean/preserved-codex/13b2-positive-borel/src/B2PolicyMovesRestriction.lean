import B2PolicyMovesCofinal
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
theorem rootedAction.restrict
    (a : rootedAction r₀' X T i) (u : ampleCarrier V δ a₀.H X) (s : stageTower V X)
    (z : Inaccessible V ℓ) (b : V.mem ℓ σ) (d : V.mem σ δ) (o : Inaccessible V σ)
    {t : localMove V δ a₀.H Z κ ℓ θ R M₀ g₀ (V.app a₀.H σ)} (cut : fixedSlice t r₀') :
    ∃ L q, subtreeCarrier V X T i κ ℓ t.I t.K t.Z t.V₀ t.E₁ t.E₂ L q ∧
      returnCut V (V.app a₀.H σ) κ ℓ i t.I t.K t.E₁ t.E₂ L q t.T t.f t.W₀ t.q := by
  obtain ⟨_,_,_,_,_,_,_,_,c,l₀,k₀,e₀,f₀,_⟩ := a
  obtain ⟨T',i',L',q',c',y,_⟩ := t.largeStep o d b z u s
  obtain ⟨e,g,_⟩ := t.uniqueCarrier u d o b c' c
    (cut.labels.symm.trans l₀) (cut.alphabet.symm.trans k₀)
    (cut.unary.symm.trans e₀) (cut.binary.symm.trans f₀)
  subst T' i'
  exact ⟨_,_,c',y⟩

theorem rootedAction.lower
    (a : rootedAction r₀' X T i) (r : returnFrame a₀ Q m κ μ Y Z θ η ℓ R M₀ g₀ r₀')
    (l : Woodin V δ) (u : ampleCarrier V δ a₀.H X) (s : stageTower V X)
    (z : Inaccessible V ℓ) (h : V.mem β δ) : V.mem (V.app i β) δ := by
  have v := a₀.levelsOk
  obtain ⟨σ,b,d,y,x,_⟩ := a₀.highRank l (v.ordinals l.1.1.1 (at_top _ _) _ h) r₀'.issuer.ellδ
  have n := b.1.1.1 _ y _ r.beyond
  have g : V.mem (V.app a₀.H η) (V.app a₀.H σ) :=
    (v.2 _ (below_top d) _).mpr ⟨_,n,fun _ z => z⟩
  obtain ⟨t,k⟩ := r₀'.enlarge g (column_level v d) (v.trans l.1.1.1 (below_top d))
  obtain ⟨_,_,_,w⟩ := a.restrict u s z y d b k
  rw [← w.restriction _ x]
  exact stageLevel.root l.1 v (t.step.map_ordinal t.after x (ord_mem l.1.1.1 h))
    (v.trans l.1.1.1 (at_top _ _) _ t.small _ (t.step.1.2 _ x).1)

end IU13B2.Dyadic.InternalTree.Loom
