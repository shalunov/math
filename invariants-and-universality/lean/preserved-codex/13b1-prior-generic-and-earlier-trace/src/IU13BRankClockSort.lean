import IU13BSupportFocus

namespace IU13B1.RankClock
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}

open IU13B1.Clock IU13B2.Dyadic
variable {i₂ i₃ y₀ y₁ y₂ W₀ W₁ W₂ j₀ j₁ f₁ f₂ φ χ l τ ψ σ θ : M.obj}


/-- Sort the exact range of an injective finite row. Internal
finiteness suffices even in a nonstandard ground. -/
theorem sorted (o : M.Ordinal κ) (i' : M.mem i M.omega) (m' : M.Map f i κ)
    (inj : M.InjOn f i) :
    ∃ s, Rising M s i κ ∧ ∀ y, (∃ j, M.mem j i ∧ M.app s j = y) ↔
      ∃ j, M.mem j i ∧ M.app f j = y := by
  obtain ⟨Y,r⟩ := image_graph m'
  obtain ⟨sub,c,h⟩ := r (sub_bound (M.omega_ord.1 _ i'))
  have e : M.Map f i Y :=
    ⟨m'.1,fun _ p => ⟨(h _).mpr ⟨_,p,rfl⟩,(m'.2 _ p).2⟩⟩
  obtain ⟨t,z,ht,u,v',w'⟩ := Hulls.compress o sub c
  have small := ZFCModel.trans (size_of_range u.1 u.2) (sym_bound ⟨f,e,inj,fun y l => (h y).mp l⟩)
  have back := ZFCModel.trans (show M.AtMost i Y from ⟨_,e,inj⟩) ⟨_,u.1,v'⟩
  have nat : M.mem t M.omega :=
    (ord_compare (ord_mem M.laws.omegaOne_spec.1.1 ht) M.omega_ord).resolve_left fun big =>
      smaller M.omega_card i' (ZFCModel.trans (sub_bound big) small)
  have eq : t = i := by
    rcases M.omega_ord.2.2 _ _ nat i' with h|h|h
    · exact h
    · exact (smaller (M.finite_card i') h back).elim
    exact (smaller (M.finite_card nat) h small).elim
  subst t
  obtain ⟨g,mg,_,onto,j⟩ := inverse u.1 v' u.2
  refine ⟨g,⟨widen mg sub,?_⟩,fun y => ?_⟩
  · intro a b x y hx hy ab
    obtain ⟨a',ma,rfl⟩ := u.2 _ (pair_domain mg hx).1
    obtain ⟨b',mb,rfl⟩ := u.2 _ (pair_domain mg hy).1
    rw [←map_at mg hx,←map_at mg hy,j _ ma,j _ mb]
    exact (w' _ _ ma mb).mp ab
  rw [←h]
  exact ⟨fun ⟨_,a,b⟩ => b ▸ (mg.2 _ a).1,onto y⟩

end IU13B1.RankClock
