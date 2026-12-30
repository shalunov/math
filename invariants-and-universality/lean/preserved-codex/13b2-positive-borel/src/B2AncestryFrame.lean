import B2AncestryOrder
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

variable (s₄ : linkSeries V L D E U U₁) (t₁ : pathTable V L D E J)

include s₄ t₁ in
theorem linkSeries.frame (r : ∀ i k, V.atPair I i k ↔ i ≠ k ∧ ∃ f, StageArrow V J i k f)
    (z : ∀ i k f, StageArrow V J i k f → V.mem f F) :
    fixedFrame V L I J U F ∧
    ∀ n k, V.mem n V.omega → (chartPred V I k n ↔ k = V.app D n) := by
  have step {i k f} (p : StageArrow V J i k f) : TreeStep V I i k := by
    by_cases h : i = k
    · exact .inl h
    exact .inr ((r _ _).mpr ⟨h,_,p⟩)
  have strict {i k} (m : V.atPair I i k) : V.mem i k := by
    obtain ⟨h,f,a⟩ := (r _ _).mp m
    exact (s₄.ordered t₁ a).resolve_left h
  have pr {n} (w : V.mem n V.omega) : chartPred V I (V.app D n) n := by
    refine ⟨(r _ _).mpr ⟨?_,_,s₄.mounted t₁ w⟩,?_⟩
    · exact fun e => IU16410.not_self V _ (e ▸ s₄.earlier _ w)
    intro i h
    obtain ⟨m,j,q⟩ := (r _ _).mp h
    obtain ⟨k,f,b,t,a,_⟩ := (s₄.split t₁ q).resolve_left (fun e => m e.1)
    obtain rfl := V.succ_inj w b t
    exact step a
  refine ⟨⟨s₄.levels,⟨s₄.trans,?_,fun _ _ _ _ _ _ t => (s₄.valid t₁ t).2.2,
    fun _ _ _ _ => s₄.unique t₁,?_,z⟩,fun _ _ => strict,?_,fun _ w => ⟨_,pr w⟩,?_⟩,?_⟩
  · intro i k a _ e
    rcases e with rfl|e
    · obtain ⟨f,v,_⟩ := s₄.same t₁ a
      exact ⟨_,v⟩
    exact ((r _ _).mp e).2
  · intro i k l u v w _ _ _ _ _ p q t x x₀
    obtain ⟨h,g,a⟩ := s₄.compose t₁ p q
    rw [s₄.unique t₁ t g]
    obtain ⟨y,e⟩ := (s₄.valid t₁ p).2.2.1.2 _ x₀
    exact map_at (s₄.valid t₁ g).2.2.1 (a _ _ _ e ((s₄.valid t₁ q).2.2.1.2 _ y).2)
  · intro i k l a b
    obtain ⟨_,f,p⟩ := (r _ _).mp a
    obtain ⟨_,g,q⟩ := (r _ _).mp b
    obtain ⟨h,m,_⟩ := s₄.compose t₁ p q
    apply (r _ _).mpr
    have t := V.omega_ord.2.1 _ (s₄.valid t₁ q).2.1 _ (strict b) _ (strict a)
    exact ⟨fun e => IU16410.not_self V _ (e ▸ t),_,m⟩
  · intro n w
    obtain ⟨_,p⟩ := s₄.root t₁ w
    exact step p
  intro n k w
  constructor
  · intro a
    rcases (pr w).2 _ a.1 with e|e
    · exact e
    rcases a.2 _ (pr w).1 with b|b
    · exact b.symm
    exact (IU16410.not_self V _ (V.omega_ord.2.1 _ (s₄.parents.2 _ w).1 _ (strict e) _ (strict b))).elim
  rintro rfl
  exact pr w

end IU13B2.Dyadic.InternalTree.Loom
