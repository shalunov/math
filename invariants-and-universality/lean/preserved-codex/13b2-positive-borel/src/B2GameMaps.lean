import B2GameLinks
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
variable {C₁ O₁ R₁ F₁ E₂ A₁ M₁ V₁ Y₂ : V.obj}
variable {L₀ L₁ D₀ D₁ E₀ W₀ R₀ J₂ L₂ D₂ : V.obj}

def storedRoute (V : ZFCModel.{0}) (L D E R : V.obj) :=
  (∃ F, V.Map R V.omega F) ∧
    (∀ i, V.mem i V.omega → V.Map (V.app R i) (V.app L V.empty) (V.app L i)) ∧
    (∀ x, V.mem x (V.app L V.empty) → V.app (V.app R V.empty) x = x) ∧
    ∀ n x, V.mem n V.omega → V.mem x (V.app L V.empty) →
      V.app (V.app R (V.succ n)) x = V.app (V.app E n) (V.app (V.app R (V.app D n)) x)

theorem storedRoute.elementary (s₄ : linkSeries V L D E U U₁)
    (a : storedRoute V L D E R) : rootRoutes V L D E R := by
  obtain ⟨I,J,F,p,h⟩ := s₄.realize
  obtain ⟨R',b,_⟩ := p.rootRoutes s₄ h
  obtain ⟨_,m⟩ := a.1
  obtain ⟨_,m'⟩ := b.1
  refine ⟨a.1,?_,a.2.2⟩
  intro n w
  obtain ⟨T,t⟩ := V.cut V.omega (push R (V.env R'))
    (fun s => ∃ x y, V.atPair (s 1) (s 0) x ∧ V.atPair (s 2) (s 0) y ∧ x ≠ y) (by sets16410)
  change ∀ i, V.mem i T ↔ V.mem i V.omega ∧ ∃ x y, V.atPair R i x ∧ V.atPair R' i y ∧ x ≠ y at t
  have bad n (w : V.mem n V.omega) (l : V.app R n ≠ V.app R' n) :=
    (t _).mpr ⟨w,_,_,(m.2 _ w).2,(m'.2 _ w).2,l⟩
  suffices V.app R n = V.app R' n by rw [this]; exact b.2.1 _ w
  by_contra no
  obtain ⟨i,u,c⟩ := V.laws.foundation _ (nonempty_set (bad _ w no))
  obtain ⟨g,x,y,e,r,l⟩ := (t _).mp u
  apply l
  rw [← map_at m e,← map_at m' r]
  apply graph_ext (a.2.1 _ g) (b.2.1 _ g).1
  intro z s
  rcases omega_split g with rfl|⟨k,q,rfl⟩
  · rw [a.2.2.1 _ s,b.2.2.1 _ s]
  have eq : V.app R (V.app D k) = V.app R' (V.app D k) := Classical.byContradiction
    (fun ne => c _ (s₄.earlier _ q) (bad _ (s₄.parents.2 _ q).1 ne))
  rw [a.2.2.2 _ _ q s,b.2.2.2 _ _ q s,eq]

end IU13B2.Dyadic.InternalTree.Loom
