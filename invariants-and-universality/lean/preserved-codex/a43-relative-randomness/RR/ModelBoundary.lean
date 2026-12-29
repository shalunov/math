import RR.ModelSlice
import RR.ModelComplete
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

/-- Exact remaining quantifier boundary, including the two cone conclusions. -/
theorem cofinal_iff : ADTheorem.{u} ↔
    ∀ M : Model.{u}, AD M → DC M → ∀ F : Real M → M.obj,
      DegreeMap F → OnCone (Raises F) →
      ∀ b : Real M, ∃ x, TLe b x ∧ RandomBelow F x := by
  constructor
  · intro t M ad dc F f h b
    obtain ⟨c,p⟩ := (t M ad dc F f h).1
    exact ⟨join b c,join_l _ _,p _ (join_r _ _)⟩
  intro t M ad dc F f h
  have g := random_cone ad f (t M ad dc F f h)
  exact ⟨g,jump_on_cone h g⟩

/-- What a failure of cofinality forces for *all* parametrizations above
one base. Both the Borel reader and the null code may depend on a.
All the pointwise assertions use the very same domain. -/
theorem obstruction (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    (h : OnCone (Raises F))
    (p : ¬∀ b : Real M, ∃ x, TLe b x ∧ RandomBelow F x) :
    ∃ b : Real M, ∀ a : Real M → Real M, Field (fun t => (a t).v) →
      (∀ t, TLe b (a t)) →
      ∃ (g : Real M → Real M) (C E : Real M), Field (fun t => (g t).v) ∧
      (∀ t, Reads C t (g t)) ∧ Small E ∧
      (∀ x, TLe E x → ∃ t, MartinLof x t ∧ ¬AllOpen E t) ∧
      (∀ t u, ¬AllOpen E t → ¬AllOpen E u →
        degree (a t) = degree (a u) → degree (g t) = degree (g u)) ∧
      (∀ t, ¬AllOpen E t → F (a t) = degree (g t) ∧
         TLe (a t) (g t) ∧ ¬TLe (g t) (a t) ∧
         ∀ r, TLe r (g t) → ¬MartinLof (a t) r) := by
  obtain ⟨b₀,q⟩ := Classical.not_forall.mp p
  obtain ⟨b₁,z⟩ := h
  refine ⟨join b₀ b₁,fun a d v => ?_⟩
  obtain ⟨g,C,E,l,u,s,j,w⟩ := slice_selection ad f d
  refine ⟨g,C,E,l,u,s,?_,w,fun t i => ?_⟩
  · intro x m
    obtain ⟨r,k⟩ := native_random_exists x
    exact ⟨r,k,small_avoid s m k⟩
  obtain ⟨y,e,k,n⟩ := z (a t) ((join_r _ _).trans (v t))
  obtain ⟨o,r⟩ := (degree_eq _ _).mp (e.symm.trans (j t i))
  exact ⟨j t i,k.trans o,fun s => n (o.trans s),
    fun c m b => q ⟨a t,(join_l _ _).trans (v t),g t,c,j t i,m,b⟩⟩

end RR.Internal
