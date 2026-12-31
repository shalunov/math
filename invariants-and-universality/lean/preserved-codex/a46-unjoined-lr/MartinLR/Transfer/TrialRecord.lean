import MartinLR.Transfer.Trial

/-! Both hypothetical outcomes are computed from the same input
before a sign is read. Paid trials contribute to the predictor's count. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

namespace Trial
variable {d θ j a₀ a₁ a₂ : N M} {R O Y Z B : Real M}


theorem total (a : Inside g) (p : 2≤d) (R : Real M) (s : Prop) (h n θ : N M) :
    ∃ B, Map h n d g θ s R B := by
  by_cases q : θ=0
  · exact ⟨R,by rw [Map,ite_eq_left q]; exact fun _ _ => rfl⟩
  simp only [Map,ite_eq_right q]
  exact forward (regular s (Block.portionD a _) p _ _) _

theorem same (a : Inside g) (p : 2≤d) (s : Prop) (r : RandomRows h O R)
    (u : Map h n d g θ s R Y) (v : Map h n d g θ s R Z) : Same h Y Z := by
  by_cases q : θ=0
  · simp only [Map,ite_eq_left q] at u v
    exact fun i l => (u i l).symm.trans (v i l)
  simp only [Map,ite_eq_right q] at u v
  exact outputs (regular s (Block.portionD a _) p _ _) r (fun _ _ => rfl) u v

def entry (h n : N M) (g : Fn M) (θ a b c : N M) (Y Z : Real M) :=
  Signs.record a b c θ (g (pack n Y h)) (g (pack n Z h))

theorem actual (a : Inside g) (p : 2≤d) (r : RandomRows h O R)
    (u : Map h n d g θ True R Y) (v : Map h n d g θ False R Z)
    (w : Map h n d g θ (i=1) R B) :
    Signs.actual (entry h n g θ a₀ a₁ a₂ Y Z) i=g (pack n B h) := by
  simp only [Signs.actual,entry,Signs.pos,Signs.neg,Signs.record,lo_cp,hi_cp]
  by_cases t : i=1
  · rw [ite_eq_left t]
    have x : Map h n d g θ True R B := by simpa only [t,eq_self] using w
    rw [packed n (same a p True r u x)]
  rw [ite_eq_right t]
  have x : Map h n d g θ False R B := by simpa only [t] using w
  rw [packed n (same a p False r v x)]

theorem counted (a : Inside g) (p : 2≤d) (r : RandomRows h O R)
    (u : Map h n d g θ True R Y) (v : Map h n d g θ False R Z)
    (w : Map h n d g θ (i=1) R B)
    (t : j=0 ∨ a₀=j ∧ Paid h n d g θ (i=1) B) :
    Signs.count (entry h n g θ a₀ a₁ a₂ Y Z) j i := by
  rcases t with t|⟨t,b⟩
  · exact .inl t
  right
  refine ⟨by simpa only [entry,Signs.sampled,Signs.record,lo_cp] using t,?_⟩
  by_cases q : θ=0
  · simp only [Paid,ite_eq_left q] at b
    left
    exact ⟨by simp only [Signs.threshold,entry,Signs.record,lo_cp,hi_cp,q],by
      rw [actual a p r u v w,b]⟩
  right
  simp only [Paid,Map,ite_eq_right q] at b w
  simp only [Map,ite_eq_right q,density,ite_true,ite_false] at u v
  obtain ⟨l,k⟩ := (fixed_input (Block.portionD a θ) p r u v w).mp b
  simp only [Signs.comparison,Signs.event,Signs.pos,Signs.neg,Signs.threshold,
    entry,Signs.record,lo_cp,hi_cp]
  exact fun c => k (c.mp l)

theorem record (a : Inside g) (p : 2≤d) (r : RandomRows h O R) (n θ a₀ a₁ a₂ : N M) :
    ∃ w, Signs.sampled w=a₀ ∧ Signs.prior w=a₁ ∧ Signs.target w=a₂ ∧
      ∀ i B, Map h n d g θ (i=1) R B →
        Signs.actual w i=g (pack n B h) ∧ ∀ j,
          (j=0 ∨ a₀=j ∧ Paid h n d g θ (i=1) B) → Signs.count w j i := by
  obtain ⟨Y,u⟩ := total a p R True h n θ
  obtain ⟨Z,v⟩ := total a p R False h n θ
  refine ⟨entry h n g θ a₀ a₁ a₂ Y Z,?_,?_,?_,fun _ _ w =>
    ⟨actual a p r u v w,fun _ => counted a p r u v w⟩⟩ <;>
    simp only [entry,Signs.record,Signs.sampled,Signs.prior,Signs.target,lo_cp,hi_cp]

end Trial
end Mesh
end Kernel
end CDF
end MartinLR.Transfer
