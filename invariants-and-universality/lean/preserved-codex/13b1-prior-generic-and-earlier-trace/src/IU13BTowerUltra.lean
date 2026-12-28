import IU13BTowerFilter

namespace IU13B1.Towers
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


theorem Shows.measure (c : Shows M κ μ A P f U) (p : M.Product F κ P)
    (s₁ : M.sub A F) (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ)
    (w₀ : M.mem M.omega κ) (k : M.Map f A κ) (e : M.AtMost A n) (b : M.mem n M.omega) :
    MeasureOn M κ A P U := by
  refine ⟨fun _ t => (M.laws.power_spec _ _).mp ((c _).mp t).1,?_,
    fun _ t => actual o u₀ k ((c _).mp t).2,?_,?_,fun _ _ => c.all p s₁ u₀⟩
  · obtain ⟨X,t⟩ := u₀.nonempty
    exact (c _).mpr ⟨(M.laws.power_spec _ _).mpr (fun _ j₀ => j₀),X,t,
      fun _ _ _ m₀ _ => graph_member p s₁ m₀⟩
  · intro R S q h
    have z (y) (g₀ : M.Map y A κ) : M.mem y S ↔ ¬M.mem y R :=
      (h y).trans ⟨fun j₀ => j₀.2,fun j₀ => ⟨graph_member p s₁ g₀,j₀⟩⟩
    exact (decides o u₀ l w₀ k e b z).imp
      (fun t => (c _).mpr ⟨(M.laws.power_spec _ _).mpr q,t⟩)
      (fun t => (c _).mpr ⟨(M.laws.power_spec _ _).mpr (fun _ v₀ => ((h _).mp v₀).1),t⟩)
  intro R S T x₀ y₀ z q
  exact (c _).mpr ⟨(M.laws.power_spec _ _).mpr z,merge u₀ ((c _).mp x₀).2 ((c _).mp y₀).2 q⟩

theorem Dictionary.measure (a : Dictionary M F d κ μ P S)
    (m₀ : M.Map d F M.omega) (di : M.InjOn d F) (p : M.Product F κ P)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ) (w₀ : M.mem M.omega κ)
    (e : M.mem U S) : ∃ n A, M.mem n M.omega ∧ Slice M F d n A ∧ MeasureOn M κ A P U := by
  obtain ⟨_,n,A,f,b,_,h,q,_,c⟩ := (a.2 _).mp e
  have z : Shows M κ μ A P f U := c
  exact ⟨n,A,b,h,z.measure p (fun _ t => ((h _).mp t).1) o u₀ l w₀
    (widen q (o.1 _ w₀)) (bound h m₀ di) b⟩

end IU13B1.Towers
