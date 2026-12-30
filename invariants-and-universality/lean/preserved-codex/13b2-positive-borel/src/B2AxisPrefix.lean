import B2AxisLift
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

theorem verticalStamp.lower (h : verticalStamp V T V.empty n b H) (u : takeBits V y n b)
    (m : V.Map H n γ) (w : V.mem n V.omega) (r : V.mem i n)
    (l : levelTree V γ (sectionLevels V T V.empty y)) :
    ∃ v c, V.Map v i γ ∧ V.sub v H ∧ takeBits V y i c ∧ verticalStamp V T V.empty i c v := by
  have d := (sectionLevels.read V T V.empty y).2
  have e : sectionEntry V T V.empty y n H :=
    ⟨V.empty,b,_,_,_,empty_window V n,u,rfl,rfl,rfl,verticalStamp.eq.mp h⟩
  obtain ⟨v,t,p⟩ := l.2 _ _ ⟨w,(d _ w _).mpr e,m⟩ i r
  have j := V.omega_ord.1 _ w _ r
  obtain ⟨a,c,_,_,_,q,s,rfl,rfl,rfl,k⟩ := (d _ j _).mp t
  obtain rfl := empty_cropped q
  exact ⟨v,c,l.1 _ j _ t,p,s,verticalStamp.eq.mpr k⟩

theorem axisTree.levels (z : axisTree V π κ γ ξ D₀ D₁ T U Z)
    (x : V.obj) (l : levelTree V γ (sectionLevels V T V.empty y))
    (r : levelTree V γ (sectionLevels V U V.empty y)) :
    levelTree V ξ (sectionLevels V Z x y) := by
  have o := (sectionLevels.read V Z x y).2
  constructor
  · intro n w a p
    obtain ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,h⟩ := (o _ w _).mp p
    exact (z.entry.mp h).2.2.2.1
  rintro n W ⟨w,p,m⟩ i j
  obtain ⟨a,b,_,_,_,h,g,rfl,rfl,rfl,k⟩ := (o _ w _).mp p
  obtain ⟨_,_,_,_,f,H,fm,hm,y₀,y₁,t⟩ := z.entry.mp k
  have q := V.omega_ord.2.1 _ w _ j
  have k₀ := V.omega_ord.1 _ w _ j
  obtain ⟨s,sm,sw⟩ := restrict_map m q
  obtain ⟨a',a₁⟩ := observe_prefix V x i
  have a₂ := (h.lower q).mpr a₁
  refine ⟨s,(o _ k₀ _).mpr ?_,sw⟩
  rcases t with ⟨e,t⟩|⟨u,e,t⟩
  · obtain ⟨v,c,v₀,v₁,c₁,t₀⟩ := t.lower g hm w j l
    obtain ⟨f',p₀,p₁⟩ := restrict_map fm q
    refine ⟨a',c,_,_,_,a₁,c₁,rfl,rfl,rfl,z.entry.mpr ⟨k₀,a₁.asSub,c₁.asSub,sm,
      f',v,p₀,v₀,y₀.narrow sw p₁,y₁.narrow sw v₁,.inl ⟨?_,t₀⟩⟩⟩
    exact fun i j u v k d b y s t => e i j u v k (p₁ _ d) (p₁ _ b) (q _ y) s ((a₂.within y).mp t)
  obtain ⟨v,c,v₀,v₁,c₁,t₀⟩ := t.lower g hm w j r
  obtain ⟨f',p₀,p₁⟩ := restrict_map u q
  have p₂ : V.Map f' i κ := ⟨p₀.1,fun _ k =>
    ⟨(pair_domain fm (show V.atPair f _ _ from p₁ _ (p₀.2 _ k).2)).2,(p₀.2 _ k).2⟩⟩
  refine ⟨a',c,_,_,_,a₁,c₁,rfl,rfl,rfl,z.entry.mpr ⟨k₀,a₁.asSub,c₁.asSub,sm,
    f',v,p₂,v₀,y₀.narrow sw p₁,y₁.narrow sw v₁,.inr ⟨p₀,?_,t₀⟩⟩⟩
  exact fun i j u v k d b y s t => (a₂.within y).mpr
    (e i j u v k (p₁ _ d) (p₁ _ b) (q _ y) s t)

end IU13B2.Dyadic.InternalTree.Loom
