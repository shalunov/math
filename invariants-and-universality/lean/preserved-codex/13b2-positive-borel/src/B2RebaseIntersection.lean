import B2DecodeMargin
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



theorem stageLevel.insideRank (p : stageLevel V X α D) (o : V.Ordinal α)
    (l : V.mem ℓ α) (a : V.isTrans X)
    (v : levels V δ W) (k : V.Ordinal δ) (b : V.mem ℓ δ) :
    ∀ u, V.mem u X → V.mem u (V.app W ℓ) → V.mem u D := by
  obtain ⟨_,_,Y,_,H,_,rfl,h,e⟩ := p
  have e₁ : ∀ i, V.mem i (V.succ ℓ) → V.mem i α := by
    intro i iz
    rcases (V.mem_succ _ _).mp iz with m|rfl
    · exact o.1 _ l _ m
    exact l
  have e₂ : ∀ i, V.mem i (V.succ ℓ) → V.mem i δ := by
    intro i iz
    rcases (V.mem_succ _ _).mp iz with m|rfl
    · exact k.1 _ b _ m
    exact b
  obtain ⟨B,z⟩ := V.cut (V.succ ℓ) (push W (push H (V.env X)))
    (fun s => ∃ x y, V.atPair (s 1) (s 0) x ∧ V.atPair (s 2) (s 0) y ∧ ¬ (∀ u, V.mem u (s 3) → V.mem u x → V.mem u y))
    (by sets16410)
  change ∀ i, V.mem i B ↔ V.mem i (V.succ ℓ) ∧
    ∃ x y, V.atPair W i x ∧ V.atPair H i y ∧ ¬ (∀ u, V.mem u X → V.mem u x → V.mem u y) at z
  have m := v.1.choose_spec
  have inc : ∀ u, V.mem u X → V.mem u (V.app W ℓ) → V.mem u (V.app H ℓ) := by
    by_contra no
    obtain ⟨i,t,q⟩ := V.laws.foundation B (nonempty_set ((z ℓ).mpr ⟨at_top _ _,_,_,
      (m.2 _ (below_top b)).2,(h.1.2 _ (below_top l)).2,no⟩))
    obtain ⟨it,x,y,x₁,y₁,r⟩ := (z _).mp t
    rw [← map_at m x₁] at r
    apply r
    intro u ux u₁
    obtain ⟨j,j₁,u₂⟩ := (v.2 _ (below_top (e₂ _ it)) _).mp u₁
    have j₂ := (ord_mem k b).1
    have j₃ : V.mem j ℓ := by
      rcases (V.mem_succ _ _).mp it with l₁|rfl
      · exact j₂ _ l₁ _ j₁
      exact j₁
    have j₄ := below_top j₃
    have hy := h.1.2 _ (below_top (e₁ _ j₄))
    refine (h.2 _ (below_top (e₁ _ it)) _ (pair_domain h.1 y₁).2 y₁ _ ux).mpr
      ⟨_,j₁,_,hy.1,hy.2,?_⟩
    intro w wt
    by_contra bad
    exact q _ j₁ ((z _).mpr ⟨j₄,_,_,(m.2 _ (below_top (e₂ _ j₄))).2,hy.2,
      fun f => bad (f _ (a _ ux _ wt) (u₂ _ wt))⟩)
  intro u ux u₁
  have s' := h.1.2 _ (below_top l)
  exact (h.2 _ (at_top _ _) _ (pair_domain h.1 e).2 e _ ux).mpr
    ⟨_,l,_,s'.1,s'.2,fun _ y => inc _ (a _ ux _ y) (v.trans k (below_top b) _ u₁ _ y)⟩

end IU13B2.Dyadic.InternalTree.Loom
