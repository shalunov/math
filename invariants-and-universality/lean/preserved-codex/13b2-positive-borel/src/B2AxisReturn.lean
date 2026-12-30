import B2AxisPass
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

def withinLevels (V : ZFCModel.{0}) (γ T y H n : V.obj) :=
  ∃ t, V.Map t n γ ∧ V.sub t H ∧ sectionEntry V T V.empty y n t

theorem often.section {p : V.obj → Prop} (h : often V p)
    (l : levelTree V γ (sectionLevels V T V.empty y))
    (m : V.Map H V.omega γ) (c : ∀ n, p n → withinLevels V γ T y H n) :
    ordinalProjection V γ T V.empty y := by
  refine ⟨H,m,fun i s => ?_⟩
  obtain ⟨n,w,r,q⟩ := h _ s
  obtain ⟨t,f,u,e⟩ := c _ q
  have reader := (sectionLevels.read V T V.empty y).2
  obtain ⟨v,m₁,s₁⟩ := l.2 _ _ ⟨w,(reader _ w _).mpr e,f⟩ _ r
  exact ⟨v,l.1 _ s _ m₁,fun _ t => u _ (s₁ _ t),(reader _ s _).mp m₁⟩

theorem axisTree.read (z : axisTree V π κ γ ξ D₀ D₁ T U Z)
    (d : Grid V π) (t : twinBank V κ γ ξ D₀ D₁) (s : V.sub V.omegaOne κ)
    (l : levelTree V γ (sectionLevels V T V.empty y))
    (r : levelTree V γ (sectionLevels V U V.empty y)) :
    ordinalProjection V ξ Z x y ↔
      ((relationWF V V.omega π x ∧ ordinalProjection V γ T V.empty y) ∨
      (¬relationWF V V.omega π x ∧ ordinalProjection V γ U V.empty y)) := by
  refine ⟨?_,z.pass d t s⟩
  rintro ⟨W,w,c⟩
  obtain ⟨f,m,b⟩ := symbolTape.make t.left w
  obtain ⟨H,p,q⟩ := symbolTape.make t.right w
  let A (n : V.obj) := (∃ a g, takeBits V x n a ∧ V.Map g n κ ∧ V.sub g f ∧ wellWindow V π a g n) ∧
    withinLevels V γ T y H n
  let B (n : V.obj) := (∃ a g, takeBits V x n a ∧ V.Map g n V.omega ∧ V.sub g f ∧ streamWindow V π a g n) ∧
    withinLevels V γ U y H n
  have e (n) (i : V.mem n V.omega) : A n ∨ B n := by
    obtain ⟨v,j,k,u,a,_,_,_,h,g,rfl,rfl,rfl,d₀⟩ := c n i
    obtain ⟨_,_,_,_,f',H',m₀,m₁,b',q',α⟩ := z.entry.mp d₀
    have u₀ := b.recognize b' t.left m m₀ k j i
    have u₁ := q.recognize q' t.right p m₁ k j i
    rcases α with ⟨x₁,t₀⟩|⟨x₁,y₁,t₀⟩
    · exact .inl ⟨⟨u,f',h,m₀,u₀,x₁⟩,
        H',m₁,u₁,V.empty,a,_,_,_,empty_window V n,g,rfl,rfl,rfl,verticalStamp.eq.mp t₀⟩
    exact .inr ⟨⟨u,f',h,x₁,u₀,y₁⟩,
      H',m₁,u₁,V.empty,a,_,_,_,empty_window V n,g,rfl,rfl,rfl,verticalStamp.eq.mp t₀⟩
  rcases often.pick e with a|a
  · exact .inl ⟨a.well d m (fun _ h => h.1),a.section l p (fun _ h => h.2)⟩
  exact .inr ⟨a.stream d m (fun _ h => h.1),a.section r p (fun _ h => h.2)⟩

end IU13B2.Dyadic.InternalTree.Loom
