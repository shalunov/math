import IU641FOData

open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

def vector (M : Model.{u}) (x : M.obj) := pick M.empty
  (IsSeq (fun i : N M => cls M (read M x i.v)))

theorem vectorV {x : Γ → M.obj} (hx : V A x) : V A (fun a => vector M (x a)) := by
  unfold vector
  apply V.pick (V.const _)
  unfold IsSeq
  repeat' first | with_reducible apply clsV | fo1

theorem vector_spec (M : Model.{u}) (x : M.obj) :
    IsSeq (fun i : N M => cls M (read M x i.v)) (vector M x) := by
  unfold vector
  apply pick_set
  exact seq_exists (clsV ((V.const x).rd (Num.norm (V.root M)).v))

theorem vector_over {x : M.obj} (hx : M.mem x (grid M)) :
    M.mem (vector M x) (space M (Q M)) := by
  apply (space_spec M _ _).mpr
  have h := vector_spec M x
  refine ⟨fun z => (h z).trans ?_,?_⟩
  · simp only [seq_read h]
  · intro i
    rw [seq_read h]
    exact (Q_spec M _).mpr ⟨_,((space_spec M _ _).mp hx).2 i,rfl⟩

theorem vector_eq {x y : M.obj} (hy : M.mem y (grid M)) :
    vector M x = vector M y ↔ cls3 M x = cls3 M y := by
  rw [cls3_eq hy]
  constructor
  · intro e i
    apply (cls_eq (((space_spec M _ _).mp hy).2 i)).mp
    rw [← seq_read (vector_spec M x) i,← seq_read (vector_spec M y) i,e]
  · intro h
    have eq : (fun i : N M => cls M (read M x i.v)) =
        (fun i : N M => cls M (read M y i.v)) :=
      funext fun i => (cls_eq (((space_spec M _ _).mp hy).2 i)).mpr (h i)
    unfold vector
    rw [eq]

theorem vector_onto (ad : AD M) {s : M.obj} (hs : M.mem s (space M (Q M))) :
    ∃ x, M.mem x (grid M) ∧ vector M x = s := by
  obtain ⟨es,rows⟩ := (space_spec M _ _).mp hs
  have ne (i : N M) : ∃ r : Real M, M.mem r.v (read M s i.v) := by
    obtain ⟨u,hu,e⟩ := (Q_spec M _).mp (rows i)
    rw [e]
    exact ⟨⟨u,(M.power_spec _ _).mp hu⟩,(cls_spec M _ _).mpr ⟨hu,E0_refl M u⟩⟩
  obtain ⟨r,⟨x,hx⟩,h⟩ := countable_choice_reals M ad s ne
  have mem : M.mem x (grid M) := by
    apply (space_spec M _ _).mpr
    refine ⟨fun z => (hx z).trans ?_,?_⟩
    · simp only [seq_read hx]
    · intro i
      rw [seq_read hx]
      exact real_mem _
  have eq (i : N M) : cls M (read M x i.v) = read M s i.v := by
    obtain ⟨a,ha,e⟩ := (Q_spec M _).mp (rows i)
    have h' := h i
    rw [e,cls_spec] at h'
    rw [seq_read hx,e]
    exact (cls_eq ha).mpr (E0_symm h'.2)
  refine ⟨x,mem,M.ext _ _ fun z => ?_⟩
  rw [vector_spec M x z,es z]
  simp only [eq]

/-- Functionality and both cardinal directions are conditions on a single
membership graph, with no reference to an unconstrained application field. -/
def Bijection (M : Model.{u}) (F X Y : M.obj) :=
  (∀ z, M.mem z F → ∃ x y, z = M.ordered x y ∧ M.mem x X ∧ M.mem y Y) ∧
  (∀ x, M.mem x X → ∃ y, M.atPair F x y ∧ ∀ u, M.atPair F x u → u = y) ∧
  (∀ y, M.mem y Y → ∃ x, M.atPair F x y ∧ ∀ u, M.atPair F u y → u = x)

/-- Natural coordinate map in the actual pure membership ZF+AD interface,
including models with nonstandard naturals and nonstandard finite histories. -/
theorem coordinate_bijection (M : Model.{u}) (ad : AD M) :
    ∃ F : M.obj, Bijection M F (X3 M) (space M (Q M)) ∧
      ∀ x, M.mem x (grid M) → M.atPair F (cls3 M x) (vector M x) := by
  obtain ⟨F,e⟩ := replace (grid M) ((cls3V (V.root M)).ord (vectorV (V.root M)))
  have graph (x) (hx : M.mem x (grid M)) : M.atPair F (cls3 M x) (vector M x) :=
    (e _).mpr ⟨x,hx,rfl⟩
  refine ⟨F,⟨?_,?_,?_⟩,graph⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (e _).mp hz
    exact ⟨_,_,rfl,(X3_spec M _).mpr ⟨x,hx,rfl⟩,vector_over hx⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := (X3_spec M a).mp ha
    refine ⟨_,graph _ hx,?_⟩
    intro u hu
    obtain ⟨y,hy,eq⟩ := (e _).mp hu
    obtain ⟨l,r⟩ := op_inj (M:=M) eq
    exact r.trans ((vector_eq hy).mpr l).symm
  · intro s hs
    obtain ⟨x,hx,rfl⟩ := vector_onto ad hs
    refine ⟨_,graph _ hx,?_⟩
    intro u hu
    obtain ⟨y,hy,eq⟩ := (e _).mp hu
    obtain ⟨l,r⟩ := op_inj (M:=M) eq
    exact l.trans ((vector_eq hy).mp r).symm

end IU641.FO
