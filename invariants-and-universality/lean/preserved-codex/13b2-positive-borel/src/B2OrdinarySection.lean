import B2OrdinaryAnswer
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


def scaleRequests (V : ZFCModel.{0}) : Set (copyRequest V) :=
  fun req => ∃ κ H η L I J U F params W, regularRoom V κ H η ∧
    scaleDiagram V L I J U F (V.app H κ) ∧ frameRequest V L I J U F (V.app H η) params req W

theorem scaleRequests.answer (V : ZFCModel.{0}) : branchAnswers V (scaleRequests V) := by
  rintro q ⟨_,_,_,_,_,_,_,_,_,_,h,d,s⟩
  exact (d.answer h s).1

theorem scaleDiagram.project (h : regularRoom V κ H η)
    (d₀ : scaleDiagram V L I J U F (V.app H κ))
    (hc : V.mem γ η) (tr : levelTree V γ T)
    (u : adjacentLabels V L I J X W₁ d)
    (off : ∀ n, V.mem n V.omega → ¬ V.mem n X → V.Ordinal (V.app W₁ n))
    (small : ¬ V.mem V.empty X → V.mem (V.app W₁ V.empty) η)
    (yes : ∀ n g, V.mem n V.omega → StageArrow V J V.empty n g → V.mem n X →
      V.mem (V.app W₁ n) (V.app g (V.app T (V.app d n))))
    (m : V.Map T V.omega D) :
    copiedSection V (scaleRequests V) γ T := by
  have v := h.rank.levelsOk
  have trn := v.trans h.rank.ord (below_top h.lower)
  obtain ⟨Z,R,r,z,b,t⟩ := h.words hc tr
  have inside : V.sub (V.app H η) (V.app L V.empty) := by
    exact fun _ m => d₀.contain _ (v.mono h.rank.ord (at_top _ _) h.lower _ m)
  have s₁ : labelBound V (V.app H η) T R X W₁ d :=
    ⟨fun c => v.ordinals h.rank.ord (below_top h.lower) _ (small c),
      fun _ q _ => (t _ (u.sizes.2 _ q).1).2,b⟩
  have s₂ := u.realize d₀.frame off (T:=T) (fun _ _ nw ar w =>
    ⟨inside _ (t _ (u.sizes.2 _ nw).1).2,yes _ _ nw ar w⟩)
    (inside _ z) (inside _ b) (fun _ iw => (t _ iw).1) r
  obtain ⟨B,k₀⟩ := s₂.names
  obtain ⟨q,A,s⟩ := d₀.request h [W₁,B,R,T]
  obtain ⟨W',g⟩ := s.labels d₀.frame trn s₂ s₁ k₀ m (by simp) (by simp) (by simp) (by simp)
  exact ⟨tr,q,⟨_,_,_,_,_,_,_,_,_,_,h,d₀,s⟩,_,_,_,_,_,r,g⟩

end IU13B2.Dyadic.InternalTree.Loom
