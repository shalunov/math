import B2CriticalTransfer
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

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

variable {a' : actualAlphabet V δ}

variable {P' I' : a'.ext.obj}

open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {O' C' S' : V.obj}

theorem no_self_at (x : V.obj) : ¬V.mem x x := by
  have y : V.mem x (V.pair x x) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨z,q,a⟩ := V.laws.foundation _ (nonempty_set y)
  have e : z = x := ((V.laws.pair_spec _ _ _).mp q).elim id id
  subst z
  exact fun p => a _ p y

theorem criticalMark.above (t : criticalMark V H β Z)
    (h : Inaccessible V δ) (b : V.mem β δ) (k : V.mem κ δ) (w : V.mem V.omega κ)
    (s : StrongBelow V δ Z κ) : V.mem β κ := by
  obtain ⟨l,kl,bl,ld⟩ := two_below h k b
  have co : V.mem (supportCutoff l) δ := inaccessible_no_last_rank h _
    (inaccessible_no_last_rank h _ (inaccessible_no_last_rank h _ ld))
  have kc := below_top (below_top (below_top kl))
  have o := ordinal_succ_native h.1.1
  obtain ⟨R,Y,j,r,ty,el,zx,kx,fixed,jump,inside,agr⟩ := s _ kc co _ o (at_top _ _)
  have ko := ord_mem h.1.1 k
  have one := ko.1 _ w _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have cp := below_top (below_top co)
  have a := pair_in_cutoff r o cp ((ord_mem h.1.1 ld).1 _ kl _ one) bl
  have u : V.atPair (V.app j Z) (V.succ V.empty) β := (agr _ a).mp ((t.bound _).mpr rfl)
  have tx := r.trans o (at_top _ _)
  have bx := r.ordinals o (at_top _ _) _ (below_top b)
  have by₀ := inside _ (r.ordinals o cp _ (below_top (below_top (below_top bl))))
  have eq := (image_single_entry el tx ty zx (tx _ kx _ one) bx (fixed _ one) t.bound _ by₀).mp u
  have jo := el.map_ordinal ty kx ko
  have bj := jo.1 _ jump _ (below_top (below_top (below_top bl)))
  rw [eq] at bj
  rcases h.1.1.2.2 _ _ b k with p|p|p
  · rw [p] at bj
    exact (no_self_at _ bj).elim
  · exact p
  have v := (el.mem_iff kx bx).mpr p
  exact (no_self_at _ (jo.1 _ bj _ v)).elim


end IU13B2.Dyadic.InternalTree.Loom
