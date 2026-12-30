import B2SplitZone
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

theorem matchWindow.lower (w : matchWindow V π i n x a) (s : V.sub m n)
    (t : takeBits V x m b) (u : takeBits V a m c) :
    matchWindow V π i m b c :=
  fun _ _ j k d => (t.within j).trans ((w _ _ (s _ j) (s _ k) d).trans (u.within k).symm)

theorem visibleAt.raise (h : visibleAt V K m b i) (w : V.mem m V.omega)
    (s : V.sub m n) (t : takeBits V a m b) : visibleAt V K n a i := by
  obtain ⟨k,u,p,l,e⟩ := h
  exact ⟨k,u,s _ p,(t.lower (V.omega_ord.2.1 _ w _ p)).mp l,e⟩

theorem rankTree.lower (h : rankTree V π γ κ K J A D T)
    (e : sectionEntry V T x y n W) (z : V.mem m n) :
    ∃ v, V.Map v m γ ∧ V.sub v W ∧ sectionEntry V T x y m v := by
  obtain ⟨r,t,_,_,_,cx,cy,rfl,rfl,rfl,p⟩ := e
  obtain ⟨nw,_,_,wm,b,f,_,fm,l,i,j,k⟩ := h.entry.mp p
  have mw := V.omega_ord.1 _ nw _ z
  have s := V.omega_ord.2.1 _ nw _ z
  obtain ⟨v,vm,vw⟩ := restrict_map wm s
  obtain ⟨g,gm,gf⟩ := restrict_map fm s
  obtain ⟨a₁,ar⟩ := observe_prefix V r m
  obtain ⟨a₂,at'⟩ := observe_prefix V t m
  obtain ⟨a₃,ab⟩ := observe_prefix V b m
  refine ⟨v,vm,vw,a₁,a₂,_,_,_,(cx.lower s).mp ar,(cy.lower s).mp at',rfl,rfl,rfl,
    h.entry.mpr ⟨mw,ar.asSub,at'.asSub,vm,a₃,g,ab.asSub,gm,?_,i.lower s ar ab,
      j.lower s at' ab,?_⟩⟩
  · intro i₀ k₀ u w r₀
    obtain ⟨q,y⟩ := l i₀ k₀ u (vw _ w) (gf _ r₀)
    exact ⟨(ab.within (pair_domain gm r₀).1).trans q,y⟩
  intro a e u p r t z₁ z₂ y₀ q₁ q₂
  exact k _ _ _ _ (s _ r) (s _ t) (z₁.raise mw s ab) (z₂.raise mw s ab) y₀ (gf _ q₁) (gf _ q₂)

theorem rankTree.levels (h : rankTree V π γ κ K J A D T) (x y : V.obj) :
    levelTree V γ (sectionLevels V T x y) := by
  have e := (sectionLevels.read V T x y).2
  constructor
  · intro n w v q
    obtain ⟨_,_,_,_,_,_,_,rfl,rfl,rfl,k⟩ := (e n w v).mp q
    exact (h.entry.mp k).2.2.2.1
  rintro n w ⟨p,u,_⟩ i v
  obtain ⟨f,_,m,j⟩ := h.lower ((e n p w).mp u) v
  exact ⟨_,(e i (V.omega_ord.1 _ p _ v) f).mpr j,m⟩

end IU13B2.Dyadic.InternalTree.Loom
