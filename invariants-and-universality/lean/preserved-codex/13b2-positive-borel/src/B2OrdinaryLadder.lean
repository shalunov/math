import B2OrdinaryStep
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


structure scaleLadder (V : ZFCModel.{0}) (p ρ κ f : V.obj) : Prop where
  length : V.Cofinality ρ ρ
  infinite : V.mem V.omega ρ
  height : V.Ordinal κ
  graph : V.Map f ρ κ
  cofinal : ∀ z, V.mem z κ → ∃ i, V.mem i ρ ∧ V.mem z (V.app f i)
  increasing : ∀ i j, V.mem i j → V.mem j ρ → V.mem (V.app f i) (V.app f j)
  step : ∀ i, V.mem i ρ → scaleStep V p (V.app f i) (V.app f (V.succ i))

theorem scaleLadder.build (o : V.Ordinal p) (w : V.mem V.omega p)
    (r : V.Cofinality ρ ρ) (d : V.mem V.omega ρ) :
    ∃ κ f, scaleLadder V p ρ κ f := by
  obtain ⟨H,l⟩ := levels.exists_of_ordinal r.1.1
  have lim := (rowLimit.card r.1 l d).next
  obtain ⟨F,h⟩ := relative_history_with_parameter p scaleStep.definable scaleStep.unique
    (scaleStep.existsAbove o w) r.1.1
  have u := h.increases r.1.1 (by
    intro z x oz s
    have a := scaleStep.properties oz s
    exact ⟨a.1.1.1,a.2.2.1⟩)
  obtain ⟨_,W,rfl,m,v⟩ := h
  have last := (m.2 _ (at_top _ _)).2
  have k := u _ (at_top _ _) _ last
  have eq := (v _ _ last).2 (by
    rintro ⟨b,q,t⟩
    have e := lim _ q
    exact IU16410.not_self V _ (t.symm ▸ e : V.mem ρ ρ))
  obtain ⟨f,g,a⟩ := chartRestrict m (show V.sub ρ (V.succ ρ) from fun _ i => below_top i)
    (show V.sub W W from fun _ z => z)
  refine ⟨_,f,r,d,k.1,⟨g.1,fun i q => ⟨?_,(g.2 _ q).2⟩⟩,?_,?_,?_⟩
  · rw [a _ q]
    exact k.2 _ _ q (m.2 _ (below_top q)).2
  · intro z y
    obtain ⟨i,x,b,e,t⟩ := (eq _).mp y
    exact ⟨_,b,by rwa [a _ b,map_at m e]⟩
  · intro i j z t
    have e := r.1.1.1 _ t _ z
    rw [a _ e,a _ t]
    exact (u _ (below_top t) _ (m.2 _ (below_top t)).2).2 _ _ z (m.2 _ (below_top e)).2
  intro i b
  rw [a _ b,a _ (lim _ b)]
  exact (v _ _ (m.2 _ (below_top (lim _ b))).2).1 _ _ (at_top _ _) rfl (m.2 _ (below_top b)).2

end IU13B2.Dyadic.InternalTree.Loom
