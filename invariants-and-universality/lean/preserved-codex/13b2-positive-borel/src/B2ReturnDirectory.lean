import B2ReturnSelected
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


/-- Choose on the pairs of *all* smaller widths and legitimate
    critical points, so the transported width need not be an image. -/
def returnDirectory (V : ZFCModel.{0}) (δ W C κ θ A D : V.obj) :=
  ∀ k, V.mem k C → ∀ w, V.mem w κ → V.mem k w →
    earlierDirectory V δ W (V.pair k k) w θ A D

theorem earlierWidths.returnDirectoryOf (u : earlierWidths V δ κ F)
    (l : Inaccessible V δ) (v : levels V δ W) (o : V.Ordinal θ) (t : V.mem δ θ)
    (a : V.mem A (V.app W δ)) (b : V.isTrans A) (w : V.mem κ A) (kd : V.mem κ δ) :
    ∃ D, V.mem D (V.app W δ) ∧ returnDirectory V δ W F κ θ A D := by
  have small := v.ordinals l.1.1 (at_top _ _) _ kd
  have fx := rank_subset_mem v small (fun x r => ((u x).mp r).1)
  obtain ⟨X,g⟩ := V.cartesian F κ
  obtain ⟨P,c⟩ := V.cut X (V.env X)
    (fun s => ∃ k y, s 0 = V.ordered k y ∧ V.mem k y) (by sets16410)
  change ∀ p, V.mem p P ↔ V.mem p X ∧ ∃ k y, p = V.ordered k y ∧ V.mem k y at c
  have pc := rank_subset_mem v (column_product l v fx small g) (show V.sub P X from
    fun _ z => ((c _).mp z).1)
  obtain ⟨B,z⟩ := V.relate P (V.app W δ) (push V.omega (push δ (push V.empty
    (push θ (V.env A))))) (fun s => ∃ k y, s 0 = V.ordered k y ∧
      moveCode V (s 2) (s 3) (s 4) k (s 5) (s 6) (s 1) ∧ ∃ r, s 1 = V.ordered y r)
    (by repeat first | apply moveCode.definable | apply ZFCModel.D.some |
          apply ZFCModel.D.both | apply ZFCModel.D.orderedEq)
  change V.Rel P (V.app W δ) B (fun p x => ∃ k y, p = V.ordered k y ∧
    moveCode V V.omega δ V.empty k θ A x ∧ ∃ r, x = V.ordered y r) at z
  have valid k (m : V.mem k F) x (r : V.mem x (V.app W δ)) :=
    moveCode.exact l v (H:=V.empty) (fun y p => (V.laws.empty_spec y p).elim)
      ((u _).mp m).2.1 ((u _).mp m).2.2.1 o t a b ⟨_,w⟩ r
  obtain ⟨f,m,e⟩ := select z (by
    intro p q
    obtain ⟨r,k,y,rfl,ky⟩ := (c _).mp q
    obtain ⟨h,d⟩ := (product_entry g _ _).mp r
    obtain ⟨j,s⟩ := (u k).mp h
    obtain ⟨R,Y,i,⟨a₁⟩⟩ := s.earlierIssue l v a b (b _ w _ j) ky (l.1.1.1 _ kd _ d) o t
    exact ⟨_,a₁.table,k,y,rfl,(valid _ h _ a₁.table).mpr ⟨_,_,_,_,a₁,rfl⟩,_,rfl⟩)
  obtain ⟨D,y,h⟩ := rank_image_closed l v pc m
  refine ⟨D,y,?_⟩
  intro k r ℓ lk kl j j'
  have eq : j = k := ((V.laws.pair_spec _ _ _).mp j').elim id id
  subst j
  have pe := (c _).mpr ⟨(product_entry g _ _).mpr ⟨r,lk⟩,_,_,rfl,kl⟩
  obtain ⟨a',b',q,code,d,z'⟩ := e _ pe
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) q
  obtain ⟨i,R,Y,j,q,w₁⟩ := (valid _ r _ (m.2 _ pe).1).mp code
  have eq : i = ℓ := (ordered_inj (M:=V) (w₁.symm.trans z')).1
  subst i
  exact ⟨R,Y,j,q,(h _).mpr ⟨_,pe,w₁ ▸ (m.2 _ pe).2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
