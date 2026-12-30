import B2AncestryFrame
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


variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}

def immediateArrow (V : ZFCModel.{0}) (D E I J : V.obj) :=
  ∀ n k j, V.mem n V.omega →
    (chartPred V I k n ∧ StageArrow V J k (V.succ n) j ↔ k = V.app D n ∧ j = V.app E n)

theorem linkSeries.realize (s₄ : linkSeries V L D E U U₁) :
    ∃ I J F, fixedFrame V L I J U F ∧ immediateArrow V D E I J := by
  obtain ⟨J,F,t₁,b⟩ := pathTable.build s₄.levels D E
  obtain ⟨I,c⟩ := s₄.order t₁
  obtain ⟨p,a⟩ := s₄.frame t₁ c b
  refine ⟨I,J,F,p,?_⟩
  intro n k j w
  constructor
  · rintro ⟨x,y⟩
    obtain rfl := (a _ _ w).mp x
    exact ⟨rfl,s₄.unique t₁ y (s₄.mounted t₁ w)⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨(a _ _ w).mpr rfl,s₄.mounted t₁ w⟩

def rootRoutes (V : ZFCModel.{0}) (L D E R : V.obj) :=
  (∃ F, V.Map R V.omega F) ∧
    (∀ i, V.mem i V.omega → IU13B1.Large.Elementary V (V.app L V.empty) (V.app L i) (V.app R i)) ∧
    (∀ x, V.mem x (V.app L V.empty) → V.app (V.app R V.empty) x = x) ∧
    ∀ n x, V.mem n V.omega → V.mem x (V.app L V.empty) →
      V.app (V.app R (V.succ n)) x = V.app (V.app E n) (V.app (V.app R (V.app D n)) x)

theorem fixedFrame.rootRoutes (p : fixedFrame V L I J U F)
    (s₄ : linkSeries V L D E U U₁) (h : immediateArrow V D E I J) :
    ∃ R, rootRoutes V L D E R ∧ ∀ n j, V.mem n V.omega → StageArrow V J V.empty n j → V.app R n = j := by
  obtain ⟨Z,z⟩ := V.relate V.omega F (push J (V.env V.empty))
    (fun s => StageArrow V (s 2) (s 3) (s 0) (s 1)) (by unfold StageArrow; sets16410)
  change V.Rel V.omega F Z (StageArrow V J V.empty) at z
  have y := V.laws.infinity.1.1
  have q := p.diagram
  obtain ⟨R,r,m⟩ := select z (by
    intro n w
    obtain ⟨a,t⟩ := q.arrow _ _ y w (p.root _ w)
    exact ⟨_,q.bound _ _ _ t,t⟩)
  refine ⟨R,⟨⟨_,r⟩,fun _ w => q.admissible _ _ _ y w (p.root _ w) (m _ w),
    fixedReflexive q y (m _ y),?_⟩,fun _ _ w t => q.unique _ _ _ _ (m _ w) t⟩
  intro n x w a
  have t := (s₄.parents.2 _ w).1
  have e := V.laws.infinity.1.2 _ w
  obtain ⟨b,c⟩ := (h _ _ _ w).mpr ⟨rfl,rfl⟩
  exact q.cocycle _ _ _ _ _ _ y t e (p.root _ t) (.inr b.1) (m _ t) c (m _ e) _ a

end IU13B2.Dyadic.InternalTree.Loom
