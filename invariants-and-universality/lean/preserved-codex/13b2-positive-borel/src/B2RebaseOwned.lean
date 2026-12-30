import B2RebaseDiagonals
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



def hasDiagonal (V : ZFCModel.{0}) (X : V.obj) :=
  ∀ A, V.mem A X → ∀ B, V.mem B X → ∀ I, V.mem I X → ∀ K, V.mem K X →
    ∀ q, V.mem q X → ∃ f, V.mem f X ∧ diagonalGraph V A B I K q f

theorem hasDiagonal.rank (h : Inaccessible V κ) (v : levels V κ H) :
    hasDiagonal V (V.app H κ) := by
  intro A a B b I _ K _ q _
  obtain ⟨P,t⟩ := V.cartesian A B
  obtain ⟨f,r⟩ := V.relate A B (push A (push I (push K (V.env q))))
    (fun s => diagonalRead V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
    (by unfold diagonalRead; sets16410)
  change V.Rel A B f (fun x y => diagonalRead V A I K q x y) at r
  refine ⟨_,rank_subset_mem v (column_product h v a b t) (fun _ u => (t _).mpr (r.1 _ u)),
    ?_,fun _ z _ y => r.2 _ _ z y⟩
  intro z u
  obtain ⟨x,y,l,m,e⟩ := r.1 _ u
  exact ⟨_,_,e,l,m⟩

theorem hasDiagonal.image (r : hasDiagonal V X) (e : Elementary V X Y j)
    (a : V.isTrans X) (b : V.isTrans Y) (u : V.mem A X) : hasDiagonal V Y := by
  have z : relativeTicket V (fun X _ => hasDiagonal V X) := by
    unfold hasDiagonal
    iterate 5 apply relativeTicket.each
    apply relativeTicket.some
    exact diagonalGraph.ticket V 5 4 3 2 1 0
  exact ((innerEmbedding.ofFull e a b).read z (V.env A) (fun _ => u)).mp r

theorem seedBridge.diagonal (b : seedBridge V A B f I K Z P E F)
    (h : Inaccessible V η) (v : levels V η H) (a : A = V.app H η)
    (c : subtreeOwner V X k ℓ I K Z P E F)
    (l : subtreeQuotient V A B f I K E F L q) :
    diagonalGraph V A B I K q f := by
  have model : fiberModel V η H η H A B A B f I K Z P E F L q ℓ :=
    ⟨h,v,a,h,v,a,c.labels,fun s' t => by
      obtain ⟨d,u,e⟩ := (c.tuples _).mp t
      exact ⟨_,_,u,e⟩,b.small,b,l.classes,b.target,l.map,l.onto,l.read⟩
  obtain ⟨j,d⟩ := model.constants
  constructor
  · intro z t
    obtain ⟨x,m,rfl⟩ := b.arrow.1.1 _ t
    exact ⟨_,_,rfl,m,(b.arrow.1.2 _ m).1⟩
  intro x t y _
  refine ⟨fun m => l.diagonal _ _ m,?_⟩
  rintro ⟨s',i,g,_,m,u,w,r,rfl⟩
  have z := model.constantCompare d (model.allRows i) m t (fun _ h => map_at m (u _ h))
  have e := model.diagonalAgree l (fun _ b => b) (fun _ b => b) d t
  have eq := (z.trans e).symm.trans (map_at l.map r)
  rw [← eq]
  exact (b.arrow.1.2 _ t).2

end IU13B2.Dyadic.InternalTree.Loom
