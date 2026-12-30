import B2AncestryClosure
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


structure linkSeries (V : ZFCModel.{0}) (L D E U U₁ : V.obj) : Prop where
  levels : V.Map L V.omega U
  parents : V.Map D V.omega V.omega
  edges : V.Map E V.omega U₁
  trans : ∀ i, V.mem i V.omega → V.isTrans (V.app L i)
  earlier : ∀ n, V.mem n V.omega → V.mem (V.app D n) (V.succ n)
  arrows : ∀ n, V.mem n V.omega →
    IU13B1.Large.Elementary V (V.app L (V.app D n)) (V.app L (V.succ n)) (V.app E n)
variable {ω₁ J₁ U₁ E₁ y₁ b₁ o₁ : V.obj}

variable (s₄ : linkSeries V L D E U U₁) (t₁ : pathTable V L D E J)

include s₄ t₁ in
theorem linkSeries.valid (r : StageArrow V J i k f) :
    V.mem i V.omega ∧ V.mem k V.omega ∧
      IU13B1.Large.Elementary V (V.app L i) (V.app L k) f := by
  obtain ⟨a,b,X,Y,u,v,p,_⟩ := (t₁ _ _ _).mp r
  rw [← map_at s₄.levels u,← map_at s₄.levels v] at p
  exact ⟨a,b,elementary_code.mp p⟩

include s₄ t₁ in
theorem linkSeries.same (u : V.mem i V.omega) :
    ∃ f, StageArrow V J i i f ∧ ∀ x, V.mem x (V.app L i) → V.app f x = x := by
  obtain ⟨f,e,p⟩ := elementary_self_arrow V (V.app L i)
  have d := (s₄.levels.2 _ u).2
  exact ⟨f,(t₁ _ _ _).mpr ⟨u,u,_,_,d,d,elementary_code.mpr e,.inl ⟨rfl,p⟩⟩,
    fun _ q => map_at e.1 (p _ q)⟩

include s₄ t₁ in
theorem linkSeries.advance (w : V.mem n V.omega) (r : StageArrow V J i (V.app D n) f) :
    ∃ g, StageArrow V J i (V.succ n) g ∧
      ∀ x, V.mem x (V.app L i) → V.app g x = V.app (V.app E n) (V.app f x) := by
  obtain ⟨a,_,e⟩ := s₄.valid t₁ r
  have l := s₄.arrows n w
  obtain ⟨g,b,p⟩ := actual_elementary_composition e l
  have u := V.laws.infinity.1.2 _ w
  refine ⟨g,(t₁ _ _ _).mpr ⟨a,u,_,_,(s₄.levels.2 _ a).2,(s₄.levels.2 _ u).2,
    elementary_code.mpr b,.inr ⟨_,_,_,_,w,rfl,(s₄.parents.2 _ w).2,(s₄.edges.2 _ w).2,r,?_⟩⟩,p⟩
  intro x y z q d t
  rw [← map_at l.1 t,← map_at e.1 d,← p _ q]
  exact (b.1.2 _ q).2

end IU13B2.Dyadic.InternalTree.Loom
