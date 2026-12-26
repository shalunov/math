import IU844Push
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c D f g h U V X Y A B E s x y μ ρ ε P a b d : M}
set_option maxHeartbeats 27000000
set_option maxRecDepth 7000

theorem FO.fraction (w : M) : Internal₃ (Fraction w) := by
  intro α a b r ha hb hr
  unfold Fraction InhabitedSet
  inside

theorem FO.flt (w : M) : Internal₂ (FLt w) := by
  intro α r s hr hs
  have hr₆ := FO.lift (FO.lift₅ hr)
  have hs₆ := FO.lift (FO.lift₅ hs)
  unfold FLt
  repeat' first | apply FO.fraction | apply FO.mul | in_step

theorem FO.fsum (w : M) : Internal₃ (FSum w) := by
  intro α r s t hr hs ht
  have hr₈ := FO.lift (FO.lift (FO.lift (FO.lift₅ hr)))
  have hs₈ := FO.lift (FO.lift (FO.lift (FO.lift₅ hs)))
  have ht₈ := FO.lift (FO.lift (FO.lift (FO.lift₅ ht)))
  unfold FSum
  repeat' first | apply FO.fraction | apply FO.mul | apply FO.add | in_step

def BelowSum (w a b r : M) : Prop :=
  r ∈ᵐ a ∨ r ∈ᵐ b ∨ ∃ u v t, u ∈ᵐ a ∧ v ∈ᵐ b ∧ FSum w u v t ∧ FLt w r t

theorem RSum.less (sum : RSum w a b d) (zf : ZF M) (sub : Sub ε b) :
    ∃ y, RSum w a ε y ∧ Sub y d := by
  obtain ⟨y,hy⟩ := zf.sep (BelowSum w a ε) d (by
    unfold BelowSum
    repeat' first | apply FO.fsum | apply FO.flt | in_step)
  refine ⟨y,?_,fun r h => ((hy r).1 h).1⟩
  intro r
  refine (hy r).trans ⟨And.right,fun h => ⟨(sum r).2 ?_,h⟩⟩
  rcases h with p|p|⟨u,v,t,au,bv,k⟩
  · exact .inl p
  · exact .inr (.inl (sub r p))
  · exact .inr (.inr ⟨u,v,t,au,sub v bv,k⟩)

def SamplesPrice (c μ f P ε : M) : Prop :=
  ∀ V, V ∈ᵐ P → ∃ A x, (∀ r, r ∈ᵐ A ↔ r ∈ᵐ c ∧ ¬ ∃ t, t ∈ᵐ V ∧ App f r t) ∧
    App μ A x ∧ Sub ε x

theorem SamplesPrice.charges (p : SamplesPrice c μ f P ε) (zf : ZF M)
    (bor : Borel w c D) (law : FiniteLaw w c D μ) (one : MassOne w c μ)
    (map : BorelMap c D f) (cls : ∀ V, V ∈ᵐ P → Clopen w c V) :
    ∃ ρ, Charges w c ε P ρ := by
  obtain ⟨ρ,prob,push⟩ := map.probability zf bor law one
  refine ⟨ρ,prob,?_⟩
  intro V vp
  obtain ⟨A,x,defA,ax,sub⟩ := p V vp
  have vd := bor.2.1 V (cls V vp).1
  obtain ⟨X,px⟩ := zf.preimage map.1.1 V
  have xd := map.2 V X vd px
  obtain ⟨y,xy⟩ := law.2.1.total xd
  obtain ⟨o,co,unit⟩ := one
  have diff : Diff c X A := fun r => (defA r).trans (and_congr_right fun _ => not_congr (px r).symm)
  have dis : Disj X A := fun r rx ra => ((diff r).1 ra).2 rx
  have un : Union X A c := by
    intro r
    rw [diff r]
    exact ⟨fun h => (Classical.em (r ∈ᵐ X)).imp_right (fun e => ⟨h,e⟩),
      fun h => h.elim (law.1.2.1 X xd r) And.left⟩
  have sum := law.2.2.2.2.1 X A c y x o xd (law.2.1.domain ax) dis un xy ax co
  obtain ⟨v,sv,vo⟩ := sum.less zf sub
  exact ⟨y,v,o,(push.2 V X y vd px).2 xy,sv,unit,vo⟩

end IU844
