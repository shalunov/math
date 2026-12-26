import IU882Tensor
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def CategoryQ (M : Model.{u}) (K : M.obj) :=
  Ultra M (Q M) K ∧ ∀ A, M.sub A (Q M) →
    (M.mem A K ↔ Comeager M fun z => M.mem (cls z) A)
def RandomQ (M : Model.{u}) (R : M.obj) :=
  Ultra M (Q M) R ∧ ∀ A, M.sub A (Q M) →
    (M.mem A R ↔ Conull M fun z => M.mem (cls z) A)

theorem event_eq {Y f : M.obj} {F : Real M → M.obj}
    (e : ∀ z, read M f (cls z) = F z) :
    (fun z => M.mem (cls z) (inv M (Q M) f Y)) = (fun z => M.mem (F z) Y) := by
  funext z
  apply propext
  rw [inv_spec,e,and_iff_right ((q_spec _).mpr ⟨_,rfl⟩)]

theorem cat_image {K} (h : CategoryQ M K) (a : Real M) :
    ∃ W, Ultra M (Deg M) W ∧ Cat a W ∧ Projects M (Q M) K (Deg M) W := by
  obtain ⟨f,m,e⟩ := cat_graph a
  obtain ⟨W,w,t⟩ := push_along h.1 m
  refine ⟨W,w,fun A s => ?_,f,m,t⟩
  rw [t _ s,h.2 _ (inv_sub _ _ _),event_eq e]

theorem random_image {R} (h : RandomQ M R) (I b) :
    ∃ W, Ultra M (Arrays M I) W ∧ ProductLaw M I b W ∧
      Projects M (Q M) R (Arrays M I) W := by
  obtain ⟨f,m,e⟩ := random_graph (M:=M) I b
  obtain ⟨W,w,t⟩ := push_along h.1 m
  refine ⟨W,w,fun A s => ?_,f,m,t⟩
  rw [t _ s,h.2 _ (inv_sub _ _ _),event_eq e]

/-- Literal internal graph of a Cantor map together with its real open
code for the inverse images of the 1 bits. Continuity tests both values. -/
def Coded (M : Model.{u}) (g : M.obj) (c : Real M) :=
  Maps M (C M) (C M) g ∧
  (∀ x : Real M, ∀ i : N M, M.mem i.v (read M g x.v) ↔
    ∃ w, M.mem (cp i w).v c.v ∧ Cylinder w x) ∧
  (∀ x : Real M, ∀ i : N M, ∃ w, Cylinder w x ∧ ∀ y : Real M, Cylinder w y →
    (M.mem i.v (read M g x.v) ↔ M.mem i.v (read M g y.v)))

def Reduces (M : Model.{u}) (g : M.obj) :=
  ∀ x y : Real M, E0 x y ↔ degree (view M (read M g x.v)) = degree (view M (read M g y.v))

theorem induce_injection {g} (red : Reduces M g) :
    ∃ f, Maps M (Q M) (Deg M) f ∧ inj M (Q M) f ∧
      ∀ x : Real M, read M f (cls x) = degree (view M (read M g x.v)) := by
  let F := fun x : Real M => degree (view M (read M g x.v))
  obtain ⟨f,m,e⟩ := descend (Deg M) F
    (fun h => V.degree (RV.view ((V.const g).rd h.v)))
    (fun _ => (deg_spec _).mpr ⟨_,rfl⟩) (fun x y => (red x y).mp)
  refine ⟨f,m,?_,e⟩
  intro x y hx hy u
  obtain ⟨a,rfl⟩ := (q_spec _).mp hx
  obtain ⟨b,rfl⟩ := (q_spec _).mp hy
  rw [e,e] at u
  exact (cls_eq _ _).mpr ((red _ _).mpr u)
end IU882
