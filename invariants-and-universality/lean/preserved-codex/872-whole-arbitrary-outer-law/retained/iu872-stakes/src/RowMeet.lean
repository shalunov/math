import RowSection

/-! A support is tested on two ordered independent copies. Both quantifiers
are over the original law, so all supports form a single internal set. -/
namespace IU872.ZF
universe u
variable {V : Type u}
set_option maxHeartbeats 4000000

namespace Ops.Model
variable {M : Ops V} (h : M.Model)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => M.El (h.space I D)

namespace ArrayData
variable {h} (A : h.ArrayData D q I a)
local notation "R" => M.El (h.space I h.tape)

def Fixed (G F : V) (x : X) := A.Prob fun y =>
  ∀ v, M.App G x.val v → M.App G (h.hybrid F x y).val v

def Stable (G F : V) := A.Prob (A.Fixed G F)

def FixedCode (G F x : V) :=
  ∃ B, M.E B A.law ∧ ∀ y, M.E y B ↔ M.E y (h.space I D) ∧
    ∃ t, M.E t (h.space I D) ∧ Hybrid M F x y t ∧
      ∀ v, M.App G x v → M.App G t v

theorem fixed_code (G F : V) (x : X) : A.FixedCode G F x.val ↔ A.Fixed G F x := by
  let p := fun y => ∃ t, M.E t (h.space I D) ∧ Hybrid M F x.val y t ∧
    ∀ v, M.App G x.val v → M.App G t v
  let r := fun y : X => ∀ v, M.App G x.val v → M.App G (h.hybrid F x y).val v
  have eq (y : X) : p y.val ↔ r y := by
    refine ⟨?_,fun e => ⟨_,(h.hybrid F x y).property,h.hybrid_spec F x y,e⟩⟩
    rintro ⟨t,ht,hy,ok⟩
    have e := (h.hybrid_eq F x y ⟨t,ht⟩).mp hy
    change ∀ v, M.App G x.val v → M.App G (⟨t,ht⟩ : X).val v at ok
    rw [e] at ok
    exact ok
  exact (mass_test eq).symm.trans
    (A.exact_mass (h.intro_test _ p (by unfold p Hybrid; zf_form) eq)).symm

theorem fixed_internal (G F : V) : M.Internal _ (A.Fixed G F) :=
  h.intro_test _ (A.FixedCode G F) (by unfold FixedCode Hybrid; zf_form) (A.fixed_code G F)

theorem stable_table (G : V) :
    ∃ B, ∀ F, M.E F B ↔ M.Sub F I ∧ A.Stable G F := by
  let p := fun F => ∃ W, M.E W A.law ∧
    ∀ x, M.E x W ↔ M.E x (h.space I D) ∧ A.FixedCode G F x
  obtain ⟨B,eb⟩ := h.sep (M.pow I) p (by unfold p FixedCode Hybrid; zf_form)
  refine ⟨B,fun F => (eb _).trans (and_congr h.pow ?_)⟩
  exact (mass_test (A.fixed_code G F)).symm.trans (A.exact_mass (A.fixed_internal G F)).symm

theorem hybrid_test (F G : V) (x : X) :
    M.Internal (h.space I D) (fun y =>
      ∀ v, M.App G x.val v → M.App G (h.hybrid F x y).val v) := by
  refine h.intro_test _ (fun y => ∃ t, M.E t (h.space I D) ∧ Hybrid M F x.val y t ∧
    ∀ v, M.App G x.val v → M.App G t v) (by unfold Hybrid; zf_form) ?_
  intro y
  refine ⟨?_,fun e => ⟨_,(h.hybrid F x y).property,h.hybrid_spec F x y,e⟩⟩
  rintro ⟨t,ht,hy,ok⟩
  rw [← (h.hybrid_eq F x y ⟨t,ht⟩).mp hy]
  exact ok

end ArrayData
end Ops.Model

namespace ZFAD
variable {E : V → V → Prop} (z : ZFAD E)
variable {I D a q L F H C J K G x y i n : V}
local notation "X" => z.ops.El (z.model.space I D)
local notation "R" => z.ops.El (z.model.space I z.model.tape)

theorem row_meet (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (sf : z.ops.Sub F I) (sh : z.ops.Sub H I)
    (cut : ∀ i, E i K ↔ E i F ∧ E i H)
    (f : A.Stable G F) (g : A.Stable G H) : A.Stable G K := by
  have full := (z.row_mix_iff d A sf (A.fixed_internal G H)).mp g
  apply z.model.row_ae_mono (z.model.ae_meet A.subset f full)
  rintro u ⟨fix,inner⟩
  let x := A.draws.eval u
  apply (z.row_mix_iff d A sh (Ops.Model.ArrayData.hybrid_test K G x)).mpr
  apply z.model.row_ae_mono (z.model.ae_meet A.subset fix inner)
  rintro t ⟨old,good⟩
  apply z.model.row_ae_mono good
  intro w same v xv
  rw [← z.model.hybrid_meet cut]
  exact same v (old v xv)

end ZFAD
end IU872.ZF

