import B2AncestryUnique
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
def graphComposite (V : ZFCModel.{0}) (a b c : V.obj) :=
  ∀ x y z, V.atPair a x y → V.atPair b y z → V.atPair c x z

include s₄ t₁ in
theorem linkSeries.compose (p : StageArrow V J i j a) (q : StageArrow V J j k b) :
    ∃ c, StageArrow V J i k c ∧ graphComposite V a b c := by
  obtain ⟨Y,d⟩ := V.cut V.omega (V.env J)
    (fun s => ∃ i j a b, StageArrow V (s 1) i j a ∧ StageArrow V (s 1) j (s 0) b ∧
      ¬∃ c, StageArrow V (s 1) i (s 0) c ∧ graphComposite V a b c)
    (by unfold StageArrow graphComposite; sets16410)
  change ∀ n, V.mem n Y ↔ V.mem n V.omega ∧
    ∃ i j a b, StageArrow V J i j a ∧ StageArrow V J j n b ∧
      ¬∃ c, StageArrow V J i n c ∧ graphComposite V a b c at d
  by_contra bad
  have c := (d _).mpr ⟨(s₄.valid t₁ q).2.1,_,_,_,_,p,q,bad⟩
  obtain ⟨m,g,t⟩ := V.laws.foundation _ (nonempty_set c)
  obtain ⟨_,l,r,u,v,u₁,v₁,z⟩ := (d _).mp g
  apply z
  have u₀ := (s₄.valid t₁ u₁).2.2.1
  have v₀ := (s₄.valid t₁ v₁).2.2.1
  rcases s₄.split t₁ v₁ with ⟨rfl,h⟩|⟨n,f,w,rfl,y,e⟩
  · refine ⟨_,u₁,?_⟩
    intro x y z a₁ a₂
    rwa [← map_at v₀ a₂,h _ (pair_domain v₀ a₂).1]
  have prev : ∃ a, StageArrow V J l (V.app D n) a ∧ graphComposite V u f a :=
    Classical.byContradiction fun e' => t _ (s₄.earlier _ w)
      ((d _).mpr ⟨(s₄.parents.2 _ w).1,_,_,_,_,u₁,y,e'⟩)
  obtain ⟨a',r₁,r₂⟩ := prev
  obtain ⟨b',q₁,q₂⟩ := s₄.advance t₁ w r₁
  refine ⟨_,q₁,?_⟩
  intro x y₀ z₀ a₁ a₂
  have m := (pair_domain u₀ a₁).1
  have h := (pair_domain u₀ a₁).2
  have i := map_at (s₄.valid t₁ r₁).2.2.1 (r₂ _ _ _ a₁ (((s₄.valid t₁ y).2.2.1.2 _ h).2))
  have e' := ((s₄.valid t₁ q₁).2.2.1.2 _ m).2
  rw [q₂ _ m,i,← e _ h,map_at v₀ a₂] at e'
  exact e'

end IU13B2.Dyadic.InternalTree.Loom
