import IU873Essential
/-! The literal degree join, characterized independently of the listing. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


def param (a : M.obj) (j : N M) := view M (read M a j.v)
def input (a : M.obj) (z : Real M) (j : N M) :=
  join (param a j) (IU881.row M z j)

theorem input_degree {I : M.obj} (a : M.obj) (z : Real M) {j : N M} (h : M.mem j.v I) :
    read M (vector M I a z) j.v = degree (input a z j) := by
  rw [vector_get _ _ h,asN_v];rfl

theorem input_param {I a : M.obj} (h : lists M I a) {j : N M} (u : M.mem j.v I) :
    (param a j).v = read M a j.v := by
  let r : Real M := ⟨_,(M.power_spec _ _).mp (h.2.2 _ u)⟩
  exact congrArg Real.v (view_eq r)

def Matched (S a : M.obj) (b : Real M) :=
  ∀ j : N M, M.mem j.v S → TLe (param a j) b

def Incidence (S a : M.obj) (z : Real M) (d : M.obj) :=
  ∀ j : N M, M.mem j.v S → Below (input a z j) d

theorem join_iff (x y z : Real M) :
    TLe (join x y) z ↔ TLe x z ∧ TLe y z :=
  ⟨fun h => ⟨(join_l _ _).trans h,(join_r _ _).trans h⟩,fun h => join_le h.1 h.2⟩

namespace Listing
variable {S : M.obj} (l : Listing M S)

def joint (a : M.obj) (b z : Real M) :=
  join b (woven l.m (fun r => input a z (l.index r)))

theorem inputsD (a : M.obj) (z : Real M) :
    FamilyR M (fun r => input a z (l.index r)) := fun i =>
  joinV (RV.view ((V.const _).rd (l.indexD i).v)) (rowV (RV.const _) (l.indexD i))

theorem joint_lub (u : M.sub S M.omega) (a : M.obj) (b z y : Real M) :
    TLe (l.joint a b z) y ↔ TLe b y ∧
      ∀ j : N M, M.mem j.v S → TLe (input a z j) y := by
  rw [joint,join_iff,woven_lub (l.inputsD a z) l.positive]
  apply and_congr_right
  intro _
  constructor
  · intro h j t
    obtain ⟨r,v,rfl⟩ := l.index_onto j t
    exact h r v
  exact fun h _ t => h _ (l.index_mem u t)

theorem joint_unique (u : M.sub S M.omega) (a : M.obj) (b z : Real M)
    (l' : Listing M S) :
    degree (l.joint a b z) = degree (l'.joint a b z) := by
  apply (degree_eq _ _).mpr
  exact ⟨(l.joint_lub u _ _ _ _).mpr ((l'.joint_lub u _ _ _ _).mp (TLe.refl _)),
    (l'.joint_lub u _ _ _ _).mpr ((l.joint_lub u _ _ _ _).mp (TLe.refl _))⟩

theorem joint_packed (u : M.sub S M.omega) {a : M.obj} {b : Real M}
    (p : Matched S a b) (z : Real M) :
    degree (l.joint a b z) = degree (join b (l.packed z)) := by
  apply (degree_eq _ _).mpr
  constructor
  · apply (l.joint_lub u _ _ _ _).mpr
    refine ⟨join_l _ _,fun j h => join_le ((p j h).trans (join_l _ _)) ?_⟩
    exact ((l.packed_le u z _).mp (TLe.refl _) j h).trans (join_r _ _)
  · have h := (l.joint_lub u a b z _).mp (TLe.refl _)
    exact join_le h.1 ((l.packed_le u _ _).mpr fun j t => (join_r _ _).trans (h.2 j t))

theorem joint_law (u : M.sub S M.omega) {a : M.obj} {b : Real M}
    (p : Matched S a b) (P : M.obj → Prop) :
    Fair M (fun z => P (degree (l.joint a b z))) ↔
      Fair M (fun r => P (degree (join b r))) := by
  simp only [l.joint_packed u p]
  exact l.packed_fair u (fun r => P (degree (join b r)))

theorem lower_criterion (u : M.sub S M.omega) {I a H : M.obj} {b : Real M}
    (h : ImageLaw I a H b) :
    Fair M (fun z => Below (l.joint a b z) (output I a H z)) ↔
      Fair M (fun z => Incidence S a z (output I a H z)) := by
  constructor
  · intro t
    exact fair_mono t fun _ v j c y e => ((l.joint_lub u _ _ _ y).mp (v y e)).2 j c
  intro t
  exact fair_mono (fair_both (base_below_output h) t) fun _ v y e =>
    (l.joint_lub u _ _ _ _).mpr ⟨v.1 y e,fun j c => v.2 j c y e⟩

end Listing
end IU873
