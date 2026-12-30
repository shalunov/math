import B2AncestryPeel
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
theorem linkSeries.identity (r : StageArrow V J i i f) :
    ∀ x, V.mem x (V.app L i) → V.app f x = x := by
  rcases s₄.split t₁ r with ⟨_,b⟩|⟨n,g,nw,rfl,p,_⟩
  · exact b
  have q := s₄.earlier _ nw
  rcases s₄.ordered t₁ p with a|a
  · rw [a] at q
    exact (IU16410.not_self V _ q).elim
  exact (IU16410.not_self V _ (V.omega_ord.2.1 _ (V.laws.infinity.1.2 _ nw) _ q _ a)).elim

include s₄ t₁ in
theorem linkSeries.unique (u : StageArrow V J i k a) (v : StageArrow V J i k b) :
    a = b := by
  obtain ⟨Y,d⟩ := V.cut V.omega (V.env J)
    (fun s => ∃ i a b, StageArrow V (s 1) i (s 0) a ∧ StageArrow V (s 1) i (s 0) b ∧ a ≠ b)
    (by unfold StageArrow; sets16410)
  change ∀ n, V.mem n Y ↔ V.mem n V.omega ∧
    ∃ i a b, StageArrow V J i n a ∧ StageArrow V J i n b ∧ a ≠ b at d
  by_contra no
  have w := (d _).mpr ⟨(s₄.valid t₁ u).2.1,_,_,_,u,v,no⟩
  obtain ⟨m,c,z⟩ := V.laws.foundation _ (nonempty_set w)
  obtain ⟨_,j,g,h,b₁,b₂,l⟩ := (d _).mp c
  apply l
  apply graph_ext (s₄.valid t₁ b₁).2.2.1 (s₄.valid t₁ b₂).2.2.1
  intro x y
  by_cases e : j = m
  · subst j
    rw [s₄.identity t₁ b₁ _ y,s₄.identity t₁ b₂ _ y]
  obtain ⟨n,f₁,q,e₁,a₁,p₁⟩ := (s₄.split t₁ b₁).resolve_left (fun h => e h.1)
  obtain ⟨n',f₂,r,e₂,a₂,p₂⟩ := (s₄.split t₁ b₂).resolve_left (fun h => e h.1)
  obtain rfl := V.succ_inj q r (e₁.symm.trans e₂)
  have m₁ : V.mem (V.app D n) m := e₁.symm ▸ s₄.earlier _ q
  have g₀ : f₁ = f₂ := Classical.byContradiction (fun t =>
    z _ m₁ ((d _).mpr ⟨(s₄.parents.2 _ q).1,_,_,_,a₁,a₂,t⟩))
  rw [p₁ _ y,p₂ _ y,g₀]

end IU13B2.Dyadic.InternalTree.Loom
