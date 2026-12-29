import RR.ModelReverse
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

open Listing Reading

/-- The actual AD representative on one fixed family. The null code E
and representative g are chosen before the internally finite family of
edges. The mass record is fixed before the sample. -/
theorem selected_piece (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    {a : Real M → Real M} {D : Real M} (d : Field (fun t => (a t).v))
    (s : Small D) (v : ∀ x y, ¬AllOpen D x → ¬AllOpen D y → degree x = degree y →
      degree (a x) = degree (a y)) :
    ∃ (g : Real M → Real M) (C E : Real M), Field (fun x => (g x).v) ∧
      (∀ t, Reads C t (g t)) ∧ Small E ∧ (∀ x, ¬AllOpen E x → ¬AllOpen D x) ∧
      (∀ x, ¬AllOpen E x → F (a x) = degree (g x)) ∧
      (∀ x y, ¬AllOpen E x → ¬AllOpen E y → degree x = degree y →
        degree (g x) = degree (g y)) ∧
      ∀ (T : N M → Real M → Real M), FamilyD M T → ∀ n : N M,
        ∃ (B O R : Real M) (p : Op M),
          Bound B (S 1) ∧ Positive (fun x => ¬OpenAt B (S 1) x) ∧
          (∀ i m x, Trigger R i m x ↔ Above O i x m) ∧
          (∀ x, ¬OpenAt B (S 1) x → ¬AllOpen E x ∧
            (∀ i, bit (visible g x) i = 1 ↔ OpenAt O i x) ∧
            run (decode M) (join R (graph x)) = visible g x ∧
            Below (visible g x) (join R (graph x))) ∧
          ∀ i, i < n → ∀ x, ¬OpenAt B (S 1) x → ¬OpenAt B (S 1) (T i x) →
            degree x = degree (T i x) →
              applyAt p i (visible g x) = visible g (T i x) := by
  obtain ⟨g,C,E,w,r,u,b,j,h⟩ := select_common ad f d s v
  refine ⟨g,C,E,w,r,u,b,j,h,fun T t n => ?_⟩
  obtain ⟨B,O,R,p,m,l,y,x,q⟩ := common_piece ad w u h t n
  refine ⟨B,O,R,p,m,l,y,fun x' k => ?_,q⟩
  obtain ⟨v,z,g⟩ := x x' k
  exact ⟨v,z,g,decode M,g⟩

end RR.Internal
