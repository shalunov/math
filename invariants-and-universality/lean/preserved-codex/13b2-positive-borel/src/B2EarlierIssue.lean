import B2EarlierOffered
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


theorem lawfulWidth.earlierIssue (s : lawfulWidth V V.omega δ V.empty k)
    (l : Inaccessible V δ) (v : levels V δ W)
    (y : V.mem A (V.app W δ)) (m : V.isTrans A) (p : V.mem k A)
    (u : V.mem k ℓ) (x : V.mem ℓ δ) (o : V.Ordinal θ) (t : V.mem δ θ) :
    ∃ R Y j, Nonempty (localMove V δ W V.empty k ℓ θ R Y j A) := by
  obtain ⟨d,a,_,z⟩ := lawfulWidth.iff.mp s
  have r := strong_issuers v l (fun y w => (V.laws.empty_spec y w).elim) d a o t z
  obtain ⟨R,Y,j,h⟩ := r.2.2 _ x u
  exact ⟨R,Y,j,choose_local_move (issuerCode.read l v d a u x o t y ⟨_,p⟩ h) m⟩

theorem earlierWidths.tables (u : earlierWidths V δ κ F)
    (l : Inaccessible V δ) (v : levels V δ W) (o : V.Ordinal θ) (t : V.mem δ θ)
    (a : Inaccessible V η) (w : V.mem η δ) (k₀ : V.mem κ ℓ) (s : V.mem ℓ η) :
    ∀ k, V.mem k F → earlierOffer V (V.app W η) V.omega k ℓ := by
  intro k m
  obtain ⟨r,z⟩ := (u k).mp m
  have kl := (ord_mem a.1.1 s).1 _ k₀ _ r
  have d := a.1.1.1 _ s _ kl
  obtain ⟨R,Y,j,⟨g⟩⟩ := z.earlierIssue l v (column_level v w) (v.trans l.1.1 (below_top w))
    (v.ordinals l.1.1 (below_top w) _ d) kl (l.1.1.1 _ w _ s) o t
  obtain ⟨U,b⟩ := v.restrict l.1.1 w
  have eq := v.agree b l.1.1 (below_top w) (at_top _ _)
  have c := g.subtreeLow a b eq s
  have offer {X Y E : V.obj} (x : V.mem X (V.app W η)) (y : V.mem Y (V.app W η))
      (m : V.Map E (V.power X) (V.power Y)) : earlierTable V (V.app W η) X Y E := by
    rw [eq] at x y ⊢
    exact earlierTable.rank a b x y m
  refine ⟨_,c.labels,_,c.tuples,_,c.src,_,c.dst,_,c.unary,_,c.binary,
    fun x _ => (g.edge.labels x).trans subtreeTuples.distinct.symm,
    fun x _ => (g.edge.tuples x).trans subtreeTuples.plain.symm,
    earlierProduct.iff.mpr g.edge.sourcePairs,earlierProduct.iff.mpr g.edge.targetPairs,?_,?_⟩
  · exact offer c.tuples c.labels g.edge.table
  exact offer c.src c.dst g.edge.table₂

end IU13B2.Dyadic.InternalTree.Loom
