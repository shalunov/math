import B2AxisSizeRoom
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


theorem regularRoom.words (h : regularRoom V κ H η)
    (m : V.mem γ η) (t : levelTree V γ T) :
    ∃ Z R, nodeEdges V Z R ∧ V.mem Z (V.app H η) ∧ V.mem R (V.app H η) ∧
      ∀ i, V.mem i V.omega → V.sub (V.app T i) Z ∧ V.mem (V.app T i) (V.app H η) := by
  obtain ⟨D,p⟩ := V.cartesian V.omega γ
  have v := h.rank.levelsOk
  have l := (v.restrict h.rank.ord h.lower).choose_spec
  have a := h.target
  rw [v.agree l h.rank.ord (below_top h.lower) (at_top _ _)] at a ⊢
  have y := a.1.product a.2.omega (l.ordinals a.1.ord (at_top _ _) _ m) p
  have z := a.1.power y
  obtain ⟨R,r⟩ := nodeEdges.exists_edges V (V.power D)
  refine ⟨_,_,r,z,rank_subset_mem l (a.1.power z) ?_,?_⟩
  · intro q t
    obtain ⟨i,j,u,w,rfl,_⟩ := (r _).mp t
    apply (V.laws.power_spec _ _).mpr
    intro x t
    rcases (V.laws.pair_spec _ _ _).mp t with rfl|rfl
    · exact u
    exact w
  intro i iw
  have b : V.sub (V.app T i) (V.power D) := fun _ c => finiteWord.bound p iw (t.1 _ iw _ c)
  exact ⟨b,rank_subset_mem l z b⟩

theorem regularRoom.request (h : regularRoom V κ H η)
    (p₀ : fixedFrame V L I J U F) (x : V.app L V.empty = V.app H κ) (params : List V.obj) :
    ∃ req W, frameRequest V L I J U F (V.app H η) params req W := by
  have i : V.mem (V.app H η) (V.app L V.empty) := by
    rw [x]
    exact column_level h.rank.levelsOk h.lower
  obtain ⟨L',u⟩ := p₀.cut i (h.rank.levelsOk.trans h.rank.ord (below_top h.lower))
  obtain ⟨J',diag,p,_⟩ := u.diagram
  have g : fixedFrame V L' I J' (V.sUnion U) (V.power (V.sUnion F)) :=
    ⟨u.domain,diag,p₀.forward,p₀.trans,p₀.pred,p₀.root⟩
  obtain ⟨P,A,T,f,π,R,E,W,s,c,l,r,_,_,req,t⟩ := g.unbounded
    (show chartBase V (V.app L' V.empty) by rw [u.start];exact h.target.2) params
  exact ⟨req,W,⟨L',J',P,A,T,f,π,R,E,u.start,g,p,s,c,l,r,t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
