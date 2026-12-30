import B2CriticalComparison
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

def cutsOrder (V : ZFCModel.{0}) (X T G : V.obj) :=
  V.Map G X T ∧ V.Onto G X T ∧ V.Ordinal T ∧
    ∀ x y, V.mem x X → V.mem y X → V.mem x y → V.mem (V.app G x) (V.app G y)

theorem cut_ordinal_type (o : V.Ordinal γ) (s : V.sub X γ) :
    ∃ T G, cutsOrder V X T G := by
  obtain ⟨E,e⟩ := V.relate X X (V.env X) (fun u => V.mem (u 0) (u 1)) (by sets16410)
  have wf : InternallyWellFounded V X E := by
    rintro B c ⟨x,l⟩
    obtain ⟨i,j,p⟩ := V.laws.foundation B (fun z => V.laws.empty_spec _ (z ▸ l))
    exact ⟨i,j,fun k v d => p _ ((e.2 k i (c _ v) (c _ j)).mp d) v⟩
  obtain ⟨T,G,h,t⟩ := actual_internal_collapse_total wf
  have m := h.2.1.map
  have r (x) (i : V.mem x X) (y) : V.mem y (V.app G x) ↔
      ∃ z, V.mem z X ∧ V.mem z x ∧ y = V.app G z := by
    rw [h.2.2.2 _ _ (m.2 _ i).2]
    constructor
    · rintro ⟨z,w,p,k⟩
      exact ⟨z,w,(e.2 _ _ w i).mp p,(map_at m k).symm⟩
    rintro ⟨z,w,p,rfl⟩
    exact ⟨z,w,(e.2 _ _ w i).mpr p,(m.2 _ w).2⟩
  have up (x y) (i : V.mem x X) (j : V.mem y X) (k : V.mem x y) :=
    (r y j _).mpr ⟨x,i,k,rfl⟩
  refine ⟨T,G,m,t,⟨?_,?_,?_⟩,up⟩
  · intro x i y j
    obtain ⟨a,l,rfl⟩ := t _ i
    obtain ⟨b,p,_,rfl⟩ := (r a l _).mp j
    exact (m.2 _ p).1
  · intro x i y j z k
    obtain ⟨a,l,rfl⟩ := t _ i
    obtain ⟨b,p,q,rfl⟩ := (r a l _).mp j
    obtain ⟨c,u,v,rfl⟩ := (r b p _).mp k
    exact up _ _ u l (o.2.1 _ (s _ l) _ q _ v)
  intro x y i j
  obtain ⟨a,l,rfl⟩ := t _ i
  obtain ⟨b,p,rfl⟩ := t _ j
  rcases o.2.2 _ _ (s _ l) (s _ p) with z|z|z
  · exact .inl (congrArg _ z)
  · exact .inr (.inl (up _ _ l p z))
  exact .inr (.inr (up _ _ p l z))

end IU13B2.Dyadic.InternalTree.Loom
