import B2ReturnClosure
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


theorem localMove.returnQuotient (a : localMove V δ W H κ ℓ θ R Y j A)
    (h : Inaccessible V η) (v : levels V η L) (x : X = V.app L η)
    (ax : V.mem A X) (k : V.mem a.K A) (u : returnClosed V X A a.K) :
    subtreeQuotient V A a.T a.f a.I a.K a.E₁ a.E₂ a.W₀ a.q := by
  have g := a.edge
  have kx : V.mem a.K X := (x.symm ▸ v.trans h.1.1 (at_top _ _) : V.isTrans X) _ ax _ k
  have r : subtreeRoster V A a.I a.K a.E₁ a.W₀ := by
    constructor
    · intro z w
      obtain ⟨f,s,D,B,_,i,m,_,_,rfl⟩ := (g.reps z).mp w
      exact ⟨_,_,rfl,u.contains h v x ax kx m.1 m.2.map,i⟩
    intro f _ s i
    constructor
    · intro t
      obtain ⟨b,c,D,B,_,_,m,r,w,p⟩ := (g.reps _).mp t
      obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) p
      exact ⟨_,_,r,w,m.1,m.2.map⟩
    rintro ⟨D,B,r,w,d,m⟩
    have l : PartialFunctionOn V a.K A f D := ⟨d,LevyGraph.of_map m⟩
    exact (g.reps _).mpr ⟨_,_,_,_,(g.partials _).mpr ⟨_,l⟩,i,l,r,w,rfl⟩
  refine ⟨r,g.map,g.onto,?_,?_⟩
  · intro w x l z y b
    rw [← map_at g.map l,← map_at g.map b]
    exact g.membership _ _ (pair_domain g.map l).1 (pair_domain g.map b).1
  intro x y xy
  obtain ⟨s,f,t,l,q⟩ := g.diagonal _ _ xy
  obtain ⟨b,c,z,m,_⟩ := r.1 _ (pair_domain g.map q).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) z
  exact ⟨_,t,_,m,l.1.map,l.2,_,q,rfl⟩

theorem subtreeQuotient.returnSmall (u : subtreeQuotient V A T f I K E F W q)
    (v : levels V η L) (h : Inaccessible V η) (a : V.mem A (V.app L η))
    (i : V.mem I (V.app L η)) (t : V.mem T (V.app L η)) :
    V.mem W (V.app L η) ∧ V.mem q (V.app L η) := by
  obtain ⟨D,d⟩ := V.cartesian A I
  have m := column_product h v a i d
  have w : V.mem W (V.app L η) := by
    apply rank_subset_mem v m
    intro z u'
    obtain ⟨x,y,p,l,t⟩ := u.classes.1 _ u'
    exact (d _).mpr ⟨_,_,l,t,p⟩
  exact ⟨w,rank_map_mem h v w t u.map⟩

end IU13B2.Dyadic.InternalTree.Loom
