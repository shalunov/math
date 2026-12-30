import B2ReturnStart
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


theorem typeStage.promote (s₁ : typeStage V δ W H ρ κ F T)
    (a : V.mem A (V.app W δ)) (b : V.isTrans A) (p : V.mem F A) :
    typeStage V δ W H ρ κ A T := by
  obtain ⟨r,D,u,k,d,m,v⟩ := s₁.addresses
  have t := b _ p
  exact ⟨a,b,t _ s₁.crit,t _ s₁.typeMem,s₁.column,r,D,t _ u,t _ k,t _ d,m,v⟩

/-- The bound is chosen *after* the desired cut, on the stored
    enumeration column. The comparison fixes every member of the rank,
    including its non-ordinal elements. -/
theorem returnMark.cover (m₀ : returnMark a₀ Q m κ μ Y Z F)
    (l : Inaccessible V δ) (o : V.Ordinal θ) (t : V.mem δ θ)
    (ed : V.mem η δ) (f : V.mem F (V.app a₀.H η)) (ke : V.mem κ η) :
    ∃ ℓ R M i, ∃ r : localMove V δ a₀.H Z κ ℓ θ R M i (V.app a₀.H η),
      V.mem η ℓ ∧ ∃ π, Elementary V r.T (V.app i (V.app a₀.H η)) π ∧
       (∀ x, V.mem x (V.app a₀.H (V.succ η)) → V.mem x r.T ∧ V.app π x = x) ∧
       ∀ x, V.mem x (V.app a₀.H η) → V.app π (V.app r.f x) = V.app i x := by
  obtain ⟨H,T,z,st⟩ := m₀.stage
  have v := a₀.levelsOk
  have y := st.promote (column_level v ed) (v.trans l.1.1 (below_top ed)) f
  obtain ⟨b,bd,c⟩ := columnCover.make l v a₀.rankMap a₀.onto (inaccessible_no_last_rank l _ ed)
  have eb := (ord_mem l.1.1 bd).1 _ c.high _ (at_top _ _)
  have kb := (ord_mem l.1.1 bd).1 _ eb _ ke
  obtain ⟨ℓ,R,M,i,r,w,_,_⟩ := m₀.lawful.shift l v z.small y.small y.trans y.crit kb bd o t
  have q := r.issuer.ellδ
  exact ⟨_,_,_,_,r,(ord_mem l.1.1 q).1 _ w _ eb,
    y.factor_range z a₀.rankMap r (c.grow v l.1.1 q w)⟩

end IU13B2.Dyadic.InternalTree.Loom
