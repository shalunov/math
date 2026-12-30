import B2OwnBoundRows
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


structure turnRoom (V : ZFCModel.{0}) (D Z : V.obj) : Prop where
  root : V.mem D Z
  nat : V.mem V.omega Z
  trans : V.isTrans Z
  pair : ∀ x y, V.mem x Z → V.mem y Z → V.mem (V.ordered x y) Z
  insert : ∀ x y, V.mem x Z → V.mem y Z → V.mem (V.adjoin x y) Z
  graph : ∀ x y j, V.mem x Z → V.mem y Z → V.Map j x y → V.mem j Z
  small : ∀ X, V.AtMost X D → V.isTrans X → (∃ x, V.mem x X) → V.mem X Z

theorem turnRoom.obtain (V : ZFCModel.{0}) (D : V.obj) (o : V.Ordinal V.omega) :
    ∃ Z, turnRoom V D Z := by
  obtain ⟨U,t⟩ := boardCoding.store V D
  obtain ⟨β,L,b,w,r,v⟩ := finite_parameters_above V [D,V.omega,U] o
  obtain ⟨κ,H,η,a,u⟩ := regularRoom.above b w
  have l := a.rank.levelsOk
  have e := a.rank.ord
  have i := e.1 _ a.lower _ u
  have h : V.sub (V.app L β) (V.app H κ) := by
    rw [←l.agree r e (below_top i) (at_top _ _)]
    exact l.mono e (at_top _ _) i
  have tr := l.trans e (at_top _ _)
  have p := fun x y => rank_limit_closed_ordered (x:=x) (y:=y) l e a.rank.next
  refine ⟨_,h _ (v _ (by simp)),h _ (v _ (by simp)),tr,p,?_,?_,fun X c d z =>
    tr _ (h _ (v U (by simp))) _ (t X c d z)⟩
  · intro x y m n
    have pair {x y} (u : V.mem x (V.app H κ)) (v : V.mem y (V.app H κ)) :=
      tr _ (p x y u v) _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
    exact chartRankUnion e l (pair m (pair n n))
  intro x y j m n c
  obtain ⟨P,d⟩ := V.cartesian x y
  refine rank_subset_mem l (a.rank.product m n d) ?_
  intro z k
  obtain ⟨x,g,rfl⟩ := c.1 _ k
  exact (product_entry d _ _).mpr ⟨g,(c.2 _ g).1⟩

end IU13B2.Dyadic.InternalTree.Loom
