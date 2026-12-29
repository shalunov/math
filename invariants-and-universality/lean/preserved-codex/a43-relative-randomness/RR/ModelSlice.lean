import RR.ModelSelection
import YuDCNative
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

open Computes

/-- Shift the levels by one to turn the §8.2.1 exceptional set into
a legal §8.1.14 Martin-Löf test relative to any oracle reading its code. -/
theorem small_avoid {E : Real M} (m : Small E) (h : TLe E x) (u : MartinLof x r) :
    ¬AllOpen E r := by
  let p := fun i => emitAll E (cp (S (lo i)) (hi i))
  have a : Computes (bit x) p := (emitAllPC h).ap (ident.left.succ.pair ident.right)
  obtain ⟨W,l⟩ := represents a.1
  have w (j v : N M) : Mark W j v ↔ Mark E (S j) v := by
    rw [l,registers E]
    simp only [p,lo_cp,hi_cp]
  have b : Budget W := by
    intro j n
    have e : Hit W j n = Hit E (S j) n := by
      funext v
      simp only [Hit,w]
    rw [charge,e]
    exact (small_iff E).mp m _ _
  obtain ⟨j,z⟩ := u _ _ a l b
  intro f
  obtain ⟨v,l,g⟩ := f (S j)
  exact z ⟨v,(w _ _).mpr l,g⟩

theorem native_random_exists (x : Real M) : ∃ r, MartinLof x r := by
  obtain ⟨W,_,_,_,_,_,_,_,_,_,_,⟨r,q⟩,d⟩ := relative_universal_recurrence x
  exact ⟨r,(d r q).1⟩

/-- Both endpoints can use the very same code and exceptional set.
The code is fixed only after the input parametrization a. -/
theorem random_slice (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    {a : Real M → Real M} (h : Field (fun t => (a t).v)) :
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun t => (g t).v) ∧
      (∀ t, Reads C t (g t)) ∧ Small E ∧
      (∀ t, ¬ AllOpen E t → F (a t) = degree (g t)) ∧
      (∀ x, TLe E x → ∀ t, MartinLof x t → F (a t) = degree (g t)) ∧
      (∀ x y, TLe E x → TLe E y → ∀ t u, MartinLof x t → MartinLof y u →
        degree (a t) = degree (a u) → degree (g t) = degree (g u)) := by
  obtain ⟨g,C,E,l,p,s,j,r⟩ := slice_selection ad f h
  exact ⟨g,C,E,l,p,s,j,fun _ w _ z => j _ (small_avoid s w z),
    fun _ _ v w _ _ k q => r _ _ (small_avoid s v k) (small_avoid s w q)⟩

end RR.Internal
