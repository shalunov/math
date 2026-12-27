import RowSolo

/-! The no-capture alternative gives a *single* double-full event
avoiding every internal prefix collision. Countable intersection is
applied twice, each time to one actual membership graph. -/
namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 4000000

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => M.El (h.space I D)

theorem hybrid_cut (x y : X) (n : V) (e : ∀ i, M.E i F ↔ M.E i I ∧ M.E i n) :
    h.hybrid n x y = h.hybrid F x y := by
  apply (h.hybrid_eq _ _ _ _).mp
  intro i v
  rw [h.hybrid_spec n x y i v,e]
  by_cases hi : M.E i I
  · simp [hi]
  · have no (z : X) : ¬ M.App z.val i v :=
      fun a => hi (h.app_mem (h.space_iff.mp z.property) a).1
    simp [no]

def Apart (M : Ops V) (W G x y n : V) :=
  ∀ t, M.E t W → Hybrid M n x y t → ∀ v, M.App G x v → ¬ M.App G t v

namespace ArrayData
variable {h} (A : h.ArrayData D q I a)
local notation "R" => M.El (h.space I h.tape)

theorem apart_level (G : V) (x y : X) (n : V) :
    Apart M (h.space I D) G x.val y.val n ↔
      ∀ v, M.App G x.val v → ¬ M.App G (h.hybrid n x y).val v := by
  refine ⟨fun a => a _ (h.hybrid n x y).property (h.hybrid_spec n x y),?_⟩
  intro a t ht et
  rw [← (h.hybrid_eq n x y ⟨t,ht⟩).mp et] at a
  exact a

theorem apart_family (G : V) (x : X) :
    M.Family (h.space I D) M.N (fun y n => Apart M (h.space I D) G x.val y.val n.val) := by
  obtain ⟨B,_,eb⟩ := h.graph (h.space I D) M.N
    (fun y n => Apart M (h.space I D) G x.val y n) (by unfold Apart Hybrid; zf_form)
  exact ⟨B,fun y n => (eb _ _).trans (and_iff_right y.property |>.trans (and_iff_right n.property))⟩

theorem apart_outer (G : V) : M.Family (h.space I D) M.N
    (fun x n => A.Prob fun y => Apart M (h.space I D) G x.val y.val n.val) := by
  let W := h.space I D
  let p := fun x n => ∃ B, M.E B A.law ∧
    ∀ y, M.E y B ↔ M.E y W ∧ Apart M W G x y n
  obtain ⟨B,_,eb⟩ := h.graph W M.N p (by unfold p Apart Hybrid; zf_form)
  refine ⟨B,?_⟩
  intro x n
  have cp := h.test_section (apart_family G x) n
  refine (eb _ _).trans ((and_iff_right x.property).trans ((and_iff_right n.property).trans ?_))
  exact (mass_test (p:=fun y => Apart M W G x.val y n.val) (fun _ => Iff.rfl)).symm.trans
    (A.exact_mass cp).symm

def NoCollision := ∃ G, M.IsFun G (h.space I D) D ∧ A.Prob fun x => A.Prob fun y =>
  ∀ n : M.El M.N, ∀ v, M.App G x.val v → ¬ M.App G (h.hybrid n.val x y).val v

end ArrayData
end Ops.Model

namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => z.ops.El (z.model.space I D)
local notation "R" => z.ops.El (z.model.space I z.model.tape)

theorem row_count (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    {p : X → z.ops.El z.ops.N → Prop}
    (fam : z.ops.Family (z.model.space I D) z.ops.N p)
    (each : ∀ n, A.Prob fun x => p x n) : A.Prob fun x => ∀ n, p x n := by
  obtain ⟨B,eb⟩ := fam
  have cp : z.ops.Internal (z.model.space I D) (fun x => ∀ n, p x n) :=
    z.model.intro_test _ (fun x => ∀ n, E n z.ops.N → z.ops.App B x n) (by zf_form)
      (fun x => ⟨fun a n => (eb x n).mp (a _ n.property),fun a n hn => (eb x ⟨n,hn⟩).mpr (a _)⟩)
  exact (A.exact_mass cp).mpr (z.count_all (z.array_ultra d A)
    (z.model.sub_count (fun _ e => e)) ⟨B,eb⟩
    (fun n => (A.exact_mass (z.model.test_section ⟨B,eb⟩ n)).mp (each n)))

theorem row_no_collision (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (bad : A.NoHead) : A.NoCollision := by
  obtain ⟨G,fg,esc⟩ := bad
  have full := z.row_count d A (A.apart_outer G) (by
    intro n
    obtain ⟨F,e⟩ := z.model.sep I (fun i => E i n.val) (by zf_form)
    have dis := esc _ n.property F (fun _ a => ((e _).mp a).1) (fun _ a => ((e _).mp a).2)
    apply z.model.row_ae_mono dis
    intro x away
    obtain ⟨v,hv,gv,un⟩ := fg.2 _ (A.draws.eval x).property
    apply z.model.row_ae_mono (away v hv)
    intro y miss
    apply (Ops.Model.ArrayData.apart_level _ _ _ _).mpr
    intro w gw
    rw [un _ gw,z.model.hybrid_cut _ _ n.val e]
    exact miss)
  refine ⟨G,fg,z.model.row_ae_mono full ?_⟩
  intro x all
  have joint := z.row_count d A (Ops.Model.ArrayData.apart_family G (A.draws.eval x)) all
  exact z.model.row_ae_mono joint fun _ ok n => (Ops.Model.ArrayData.apart_level _ _ _ _).mp (ok n)

end ZFAD
end IU872.ZF

