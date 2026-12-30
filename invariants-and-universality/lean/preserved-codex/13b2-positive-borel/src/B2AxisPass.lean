import B2AxisNode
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

theorem empty_window (V : ZFCModel.{0}) (n : V.obj) : takeBits V V.empty n V.empty :=
  fun _ => ⟨fun h => (V.laws.empty_spec _ h).elim,And.right⟩

theorem empty_cropped (r : takeBits V V.empty n a) : a = V.empty :=
  V.laws.ext _ _ fun i => (r i).trans (empty_window V n i).symm

theorem axisTree.pass (z : axisTree V π κ γ ξ D₀ D₁ T U Z) (d : Grid V π)
    (t : twinBank V κ γ ξ D₀ D₁) (s : V.sub V.omegaOne κ)
    (h : (relationWF V V.omega π x ∧ ordinalProjection V γ T V.empty y) ∨
      (¬relationWF V V.omega π x ∧ ordinalProjection V γ U V.empty y)) :
    ordinalProjection V ξ Z x y := by
  obtain ⟨pos,neg⟩ := relation_certificates V π x
  rcases h with ⟨r,H,m,v⟩|⟨r,H,m,v⟩
  · obtain ⟨f,p,l⟩ := pos r
    have p₀ : V.Map f V.omega κ := ⟨p.1,fun _ i => ⟨s _ (p.2 _ i).1,(p.2 _ i).2⟩⟩
    obtain ⟨W,w,c,b⟩ := t.join p₀ m
    refine ⟨W,w,fun n i => ?_⟩
    obtain ⟨H',m',u,_,a,_,_,_,e,h,rfl,rfl,rfl,q⟩ := v n i
    obtain rfl := empty_cropped e
    have j := V.omega_ord.1 _ i
    obtain ⟨f',m₁,l₁⟩ := restrict_map p₀ j
    obtain ⟨W',m₂,l₂⟩ := restrict_map w j
    obtain ⟨a₀,k⟩ := observe_prefix V x n
    exact ⟨W',m₂,l₂,a₀,a,_,_,_,k,h,rfl,rfl,rfl,z.entry.mpr ⟨i,k.asSub,h.asSub,m₂,
      f',H',m₁,m',c.narrow l₂ l₁,b.narrow l₂ u,.inl ⟨l.window p l₁ k,verticalStamp.eq.mpr q⟩⟩⟩
  obtain ⟨f,l⟩ := neg r
  have p := l.1
  have p₀ : V.Map f V.omega κ :=
    ⟨p.1,fun _ i => ⟨s _ (V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _
      (p.2 _ i).1),(p.2 _ i).2⟩⟩
  obtain ⟨W,w,c,b⟩ := t.join p₀ m
  refine ⟨W,w,fun n i => ?_⟩
  obtain ⟨H',m',u,_,a,_,_,_,e,h,rfl,rfl,rfl,q⟩ := v n i
  obtain rfl := empty_cropped e
  have j := V.omega_ord.1 _ i
  obtain ⟨f',m₁,l₁⟩ := restrict_map p j
  have m₀ : V.Map f' n κ :=
    ⟨m₁.1,fun _ r => ⟨s _ (V.laws.omegaOne_spec.1.1.1 _ V.laws.omegaOne_spec.2.1 _
      (m₁.2 _ r).1),(m₁.2 _ r).2⟩⟩
  obtain ⟨W',m₂,l₂⟩ := restrict_map w j
  obtain ⟨a₀,k⟩ := observe_prefix V x n
  exact ⟨W',m₂,l₂,a₀,a,_,_,_,k,h,rfl,rfl,rfl,z.entry.mpr ⟨i,k.asSub,h.asSub,m₂,
    f',H',m₀,m',c.narrow l₂ l₁,b.narrow l₂ u,.inr ⟨m₁,l.window d l₁ k,verticalStamp.eq.mpr q⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
