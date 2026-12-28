import IU13BViewsImage

namespace IU13B1.Views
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


open IU13B2.Dyadic

theorem scale (o : M.Ordinal κ) (m' : M.Map f A κ)
    (l : M.AtMost A n) (hn : M.mem n M.omega) :
    ∃ t p, M.mem t M.omega ∧ M.sub t n ∧ Form M A κ t p f := by
  obtain ⟨Y,r'⟩ := image_graph m'
  obtain ⟨q,b,h'⟩ := r' (ZFCModel.trans l (sub_bound (M.omega_ord.1 _ hn)))
  have e : M.Map f A Y :=
    ⟨m'.1,fun _ p => ⟨(h' _).mpr ⟨_,p,rfl⟩,(m'.2 _ p).2⟩⟩
  obtain ⟨t,d₀,v',u',w',c⟩ := IU13B1.Hulls.compress o q b
  have small := ZFCModel.trans (size_of_range u'.1 u'.2)
    (ZFCModel.trans (size_of_range e (fun _ y => (h' _).mp y)) l)
  have ht : M.mem t M.omega :=
    (ord_compare (ord_mem M.laws.omegaOne_spec.1.1 v') M.omega_ord).resolve_left fun big =>
      smaller M.omega_card hn (ZFCModel.trans (sub_bound big) small)
  have sub : M.sub t n := by
    rcases M.omega_ord.2.2 _ _ ht hn with eq|mem|mem
    · exact eq ▸ fun _ i => i
    · exact M.omega_ord.2.1 _ hn _ mem
    exact (smaller (M.finite_card ht) mem small).elim
  obtain ⟨s,t₁,_,_,j⟩ := inverse u'.1 w' u'.2
  obtain ⟨g,t₀,z'⟩ := compose e u'.1
  refine ⟨t,g,ht,sub,t₀,s,⟨widen t₁ q,?_⟩,?_⟩
  · intro i k x y hx hy a₀
    obtain ⟨a,p,rfl⟩ := u'.2 _ (pair_domain t₁ hx).1
    obtain ⟨b,r₀,rfl⟩ := u'.2 _ (pair_domain t₁ hy).1
    rw [←map_at t₁ hx,←map_at t₁ hy,j _ p,j _ r₀]
    exact (c _ _ p r₀).mp a₀
  intro i y k
  have i₀ := (pair_domain t₀ k).1
  rw [←map_at t₀ k,z'.equal e u'.1 t₀ i₀]
  have n₀ := (e.2 _ i₀).1
  have val := (t₁.2 _ (u'.1.2 _ n₀).1).2
  rw [j _ n₀] at val
  exact ⟨_,val,(e.2 _ i₀).2⟩

end IU13B1.Views
