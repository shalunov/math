import B2CountColors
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

def risingTuple (V : ZFCModel.{0}) (m X z : V.obj) :=
  V.Map z m X ∧ ∀ i j, V.mem i m → V.mem j m → V.mem i j → V.mem (V.app z i) (V.app z j)

theorem ordinalAddresses (o : V.Ordinal κ) (s₁ : V.sub X κ) (l : V.AtMost X n)
    (h : V.mem n V.omega) : ∃ m z, V.mem m V.omega ∧ risingTuple V m X z ∧ V.Onto z m X := by
  obtain ⟨m,g,a,b,d,c⟩ := cut_ordinal_type o s₁
  have u := ZFCModel.trans (Fragment.size_of_range a b) l
  have v : V.mem m V.omega := (ord_compare d V.omega_ord).resolve_left
    (fun w => smaller V.omega_card h (ZFCModel.trans (sub_bound w) u))
  obtain ⟨R,t⟩ := V.relate m X (V.env g)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel m X R (fun i x => V.atPair g x i) at t
  obtain ⟨z,r,e⟩ := select t (fun i q => by
    obtain ⟨x,y,f₀⟩ := b i q
    exact ⟨x,y,f₀ ▸ (a.2 _ y).2⟩)
  have eq (i) (t₀ : V.mem i m) : V.app g (V.app z i) = i := map_at a (e _ t₀)
  refine ⟨m,z,v,⟨r,?_⟩,?_⟩
  · intro i j u₀ v₀ ij
    have p := (r.2 _ u₀).1
    have q := (r.2 _ v₀).1
    rcases o.2.2 _ _ (s₁ _ p) (s₁ _ q) with w|w|w
    · have k := (eq i u₀).symm.trans ((congrArg (V.app g) w).trans (eq j v₀))
      exact (not_self (show V.mem j j from k ▸ ij)).elim
    · exact w
    have k := c _ _ q p w
    rw [eq j v₀,eq i u₀] at k
    exact (not_self (d.2.1 _ u₀ _ k _ ij)).elim
  intro x q
  have y := (a.2 _ q).1
  have p := (r.2 _ y).1
  refine ⟨_,y,?_⟩
  rcases o.2.2 _ _ (s₁ _ p) (s₁ _ q) with w|w|w
  · exact w
  · have k := c _ _ p q w
    rw [eq _ y] at k
    exact (not_self k).elim
  have k := c _ _ q p w
  rw [eq _ y] at k
  exact (not_self k).elim

end IU13B2.Dyadic.InternalTree.Loom
