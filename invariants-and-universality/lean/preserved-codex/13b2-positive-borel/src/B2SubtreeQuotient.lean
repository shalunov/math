import B2SubtreeClasses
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


def subtreeMembership (V : ZFCModel.{0}) (E q : V.obj) :=
  ∀ w x, V.atPair q w x → ∀ z y, V.atPair q z y →
    (ShortExtenderRead V E w z false ↔ V.mem x y)

def subtreeDiagonal (V : ZFCModel.{0}) (A K I q f : V.obj) :=
  ∀ x y, V.atPair f x y → ∃ s, V.mem s I ∧ ∃ g, V.mem g A ∧
    V.Map g K A ∧ (∀ t, V.mem t K → V.atPair g t x) ∧
    ∃ w, V.atPair q w y ∧ w = V.ordered g s

structure subtreeQuotient (V : ZFCModel.{0}) (A T f I K E F W q : V.obj) : Prop where
  classes : subtreeRoster V A I K E W
  map : V.Map q W T
  onto : V.Onto q W T
  read : subtreeMembership V F q
  diagonal : subtreeDiagonal V A K I q f

theorem subtreeQuotient.rule (u : subtreeQuotient V A T f I K E F W q)
    (x : V.mem a W) (y : V.mem b W) :
    ShortExtenderRead V F a b false ↔ V.mem (V.app q a) (V.app q b) :=
  u.read _ _ (u.map.2 _ x).2 _ _ (u.map.2 _ y).2

theorem subtreeLow.realize (u : subtreeLow a₁)
    (v : levels V η W') (h : Inaccessible V η) (p : A = V.app W' η) :
    subtreeQuotient V A a₁.T a₁.f a₁.I a₁.K a₁.E₁ a₁.E₂ a₁.W₀ a₁.q := by
  have r := u.roster v h p
  have a := a₁.edge
  refine ⟨r,a.map,a.onto,?_,?_⟩
  · intro w x l z y b
    rw [← map_at a.map l,← map_at a.map b]
    exact a.membership _ _ (pair_domain a.map l).1 (pair_domain a.map b).1
  intro x y xy
  obtain ⟨s,g,t,l,q⟩ := a.diagonal _ _ xy
  obtain ⟨b,c,z,m,_⟩ := r.1 _ (pair_domain a.map q).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) z
  exact ⟨_,t,_,m,l.1.map,l.2,_,q,rfl⟩

theorem subtreeQuotient.small (u : subtreeQuotient V A T f I K E F W q)
    (v : levels V η W') (h : Inaccessible V η) (a : V.mem A (V.app W' η))
    (i : V.mem I A) (t : V.mem T (V.app W' η)) :
    V.mem W (V.app W' η) ∧ V.mem q (V.app W' η) := by
  obtain ⟨D,d⟩ := V.cartesian A I
  have m := column_product h v a (v.trans h.1.1 (at_top _ _) _ a _ i) d
  have w : V.mem W (V.app W' η) := by
    apply rank_subset_mem v m
    intro z u'
    obtain ⟨x,y,p,l,t⟩ := u.classes.1 _ u'
    exact (d _).mpr ⟨_,_,l,t,p⟩
  exact ⟨w,rank_map_mem h v w t u.map⟩

end IU13B2.Dyadic.InternalTree.Loom
