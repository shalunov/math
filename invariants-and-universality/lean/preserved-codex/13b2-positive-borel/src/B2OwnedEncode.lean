import B2OwnedDiagram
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


theorem ampleCarrier.encode (h : ampleCarrier V δ W X)
    (d : V.mem η δ) (a : Inaccessible V η) (v : levels V η H)
    (u : V.mem K (V.app H η)) (m : V.Map b V.omega X)
    (q : ownedBatch V X V.omega K b) :
    ownedDiagram V X V.omega K b (V.app H η) := by
  have st := h.stocks _ (rank_omega_mem h.large h.base)
  obtain ⟨E,L,r,t⟩ := q.dummy m st.tr
  obtain ⟨P,y⟩ := V.cartesian V.omega K
  have e := column_product a v (rank_omega_mem a v) u y
  have ax : V.sub (V.app H η) X := by
    rw [← h.base.agree v h.large.1.1 (below_top d) (at_top _ _)]
    exact fun _ j => h.contains _ (h.base.mono h.large.1.1 (at_top _ _) d _ j)
  have ep : V.mem P (V.app W δ) := by
    rw [← h.base.agree v h.large.1.1 (below_top d) (at_top _ _)] at e
    exact h.base.mono h.large.1.1 (at_top _ _) d _ e
  obtain ⟨B,c,l⟩ := r.outputs t y
  obtain ⟨β,z,n⟩ := rank_member_small a v e
  obtain ⟨p,f₀⟩ := smallDiagram.realize a v (A:=B) ⟨β,z,V.trans c n⟩
  have sub : V.sub B X := by
    intro z s
    obtain ⟨_,_,o⟩ := (l _).mp s
    exact (o.bounds r t).2.2
  have pm : V.mem p X := by
    apply h.sets _ ep _ (V.trans (sizeOfGraph f₀.graph) c)
    intro z s
    obtain ⟨x,e,rfl⟩ := f₀.graph.1 _ s
    have xm := sub _ e
    exact st.pair (st.pair xm xm) (st.pair xm (ax _ (f₀.graph.2 _ e).1))
  refine ⟨_,h.sets _ ep _ c sub,_,pm,⟨f₀.graph,fun x i y j =>
    ⟨_,(f₀.graph.2 _ i).2,_,(f₀.graph.2 _ j).2,f₀.one _ _ i j,f₀.edge _ _ i j⟩⟩,?_,?_⟩
  · intro i e
    obtain ⟨g,s,_,_,w,_⟩ := r.entry (t.2 _ e).1
    exact ⟨_,(m.2 _ e).2,_,_,w,fun k y p₀ => (l _).mpr ⟨i,k,_,_,_,(m.2 _ e).2,w,p₀⟩⟩
  intro D _ sub' f _ fm
  obtain ⟨g,gm,r'⟩ := f₀.transport fm
  exact ⟨g,returnClosed.rank a v u (V.pair D g) D ((V.laws.pair_spec _ _ _).mpr
    (.inl rfl)) sub' _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)) gm,gm,fun i t' => by
      obtain ⟨y,yf,yp⟩ := (r' _ _).mp (gm.2 _ t').2
      exact ⟨_,yf,_,(gm.2 _ t').2,yp⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
