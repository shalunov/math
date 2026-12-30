import B2AncestryLinks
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
theorem linkSeries.split (r : StageArrow V J i k f) :
    (i = k ∧ ∀ x, V.mem x (V.app L i) → V.app f x = x) ∨
    ∃ n g, V.mem n V.omega ∧ k = V.succ n ∧ StageArrow V J i (V.app D n) g ∧
      ∀ x, V.mem x (V.app L i) → V.app f x = V.app (V.app E n) (V.app g x) := by
  obtain ⟨a,b,X,Y,h,u,p,z⟩ := (t₁ _ _ _).mp r
  rw [← map_at s₄.levels h] at z
  have m := (s₄.valid t₁ r).2.2.1
  rcases z with ⟨e,q⟩|⟨n,j,g,v,w,l,y,d,e,q⟩
  · exact .inl ⟨e,fun _ n => map_at m (q _ n)⟩
  rw [← map_at s₄.parents y] at e
  rw [← map_at s₄.edges d] at q
  have c := (s₄.valid t₁ e).2.2.1
  refine .inr ⟨n,g,w,l,e,?_⟩
  intro x q'
  obtain ⟨t,z⟩ := c.2 _ q'
  exact map_at m (q _ _ _ q' z ((s₄.arrows _ w).1.2 _ t).2)

include s₄ t₁ in
theorem linkSeries.ordered (r : StageArrow V J i k f) : i = k ∨ V.mem i k := by
  obtain ⟨Y,d⟩ := V.cut V.omega (V.env J)
    (fun s => ∃ i f, StageArrow V (s 1) i (s 0) f ∧ ¬(i = s 0 ∨ V.mem i (s 0)))
    (by unfold StageArrow; sets16410)
  change ∀ n, V.mem n Y ↔ V.mem n V.omega ∧
    ∃ i f, StageArrow V J i n f ∧ ¬(i = n ∨ V.mem i n) at d
  by_contra no
  have w := (d _).mpr ⟨(s₄.valid t₁ r).2.1,_,_,r,no⟩
  obtain ⟨j,u,l⟩ := V.laws.foundation _ (nonempty_set w)
  obtain ⟨v,a,b,c,e⟩ := (d _).mp u
  apply e
  rcases s₄.split t₁ c with ⟨q,_⟩|⟨n,g,nw,rfl,p,_⟩
  · exact .inl q
  have q := s₄.earlier _ nw
  have m : a = V.app D n ∨ V.mem a (V.app D n) := Classical.byContradiction fun t =>
    l _ q ((d _).mpr ⟨(s₄.parents.2 _ nw).1,_,_,p,t⟩)
  right
  rcases m with rfl|t
  · exact q
  exact V.omega_ord.2.1 _ v _ q _ t

end IU13B2.Dyadic.InternalTree.Loom
