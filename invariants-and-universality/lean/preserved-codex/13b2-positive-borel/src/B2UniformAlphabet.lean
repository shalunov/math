import B2NewSections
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

theorem below_first_count (h : V.mem k V.omegaOne) : V.AtMost k V.omega := by
  obtain ⟨d,⟨c,w⟩,u,t⟩ := small_index V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1 h
  rcases w with rfl | a
  · exact t
  rcases V.laws.omegaOne_spec.2.2 _ c a with r|r
  · rw [r] at u
    exact (InternalTree.not_self u).elim
  exact (InternalTree.not_self (c.1.1 _ r _ u)).elim

theorem rank_ceiling (V : ZFCModel.{0}) (B : V.obj) :
    ∃ κ, V.Ordinal κ ∧ V.sub V.omegaOne κ ∧ ¬V.AtMost κ (V.power B) := by
  obtain ⟨d,z,f,m,l,_⟩ := V.laws.choice (V.power B)
  obtain ⟨k,c,r⟩ := IU13B1.SmallNames.larger_infinite z
  have n : ¬V.AtMost k (V.power B) :=
    fun h => smaller c.1 r (ZFCModel.trans h ⟨f,m,l⟩)
  rcases ord_compare c.1.1 V.laws.omegaOne_spec.1.1 with s|s
  · exact ⟨k,c.1.1,s,n⟩
  exact ⟨_,V.laws.omegaOne_spec.1.1,fun _ h => h,fun h =>
    n (ZFCModel.trans (sub_bound (V.laws.omegaOne_spec.1.1.1 _ s)) h)⟩

def rankRows (V : ZFCModel.{0}) (D κ B f : V.obj) :=
  V.Map f κ (V.power B) ∧ ∀ i, V.mem i κ → ∀ p k, V.mem (V.ordered p k) B →
    (V.mem (V.ordered p k) (V.app f i) ↔ V.atPair D (V.ordered i p) k)

theorem rankRows.make (V : ZFCModel.{0}) (D κ B : V.obj) : ∃ f, rankRows V D κ B f := by
  obtain ⟨T,d⟩ := V.relate κ B (V.env D)
    (fun s => ∃ p k z, s 1 = V.ordered p k ∧ z = V.ordered (s 0) p ∧ V.atPair (s 2) z k)
    (by sets16410)
  obtain ⟨U,e⟩ := V.relate κ (V.power B) (push B (V.env T))
    (fun s => ∀ z, V.mem z (s 1) ↔ V.mem z (s 2) ∧ V.atPair (s 3) (s 0) z)
    (by sets16410)
  obtain ⟨f,m,v⟩ := select e (by
    intro i _
    obtain ⟨Y,y⟩ := V.cut B (push T (V.env i)) (fun s => V.atPair (s 1) (s 2) (s 0))
      (by sets16410)
    exact ⟨Y,(V.laws.power_spec _ _).mpr fun _ h => ((y _).mp h).1,y⟩)
  refine ⟨f,m,fun i h p k t => ?_⟩
  have y : ∀ z, V.mem z (V.app f i) ↔ V.mem z B ∧ V.atPair T i z := v _ h
  rw [y,d.2 _ _ h t]
  refine ⟨?_,fun r => ⟨t,p,k,_,rfl,rfl,r⟩⟩
  rintro ⟨_,a,b,z,s,rfl,l⟩
  change V.ordered p k = V.ordered a b at s
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) s
  exact l

end IU13B2.Dyadic.InternalTree.Loom
