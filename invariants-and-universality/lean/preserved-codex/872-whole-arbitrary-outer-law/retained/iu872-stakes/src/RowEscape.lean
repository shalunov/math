import RowTrim

/-! If F is not a support, almost every frozen F-section has no atoms.
Here a null level set is witnessed by the original internal cover law. -/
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

def Escapes (G F : V) := A.Prob fun x => ∀ v, M.E v D →
  A.Prob fun y => ¬ M.App G (h.hybrid F x y).val v

def NoHead := ∃ G, M.IsFun G (h.space I D) D ∧
  ∀ n, M.E n M.N → ∀ F, M.Sub F I → M.Sub F n → A.Escapes G F

theorem level_internal (x : X) (F G v : V) :
    M.Internal (h.space I D) (fun y => M.App G (h.hybrid F x y).val v) := by
  refine h.intro_test _ (fun y => ∃ t, M.E t (h.space I D) ∧ Hybrid M F x.val y t ∧
    M.App G t v) (by unfold Hybrid; zf_form) ?_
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

theorem row_trace (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a) :
    z.ops.TraceUltra (z.model.space I D) A.Prob :=
  z.model.test_congr (z.model.mass_ultra (z.array_ultra d A)) fun _ cp =>
    (A.exact_mass cp).symm

theorem row_escape (d : z.model.Degrees D q L) (A : z.model.ArrayData D q I a)
    (fg : z.ops.IsFun G (z.model.space I D) D)
    (sf : z.ops.Sub F I) (no : ¬ A.Stable G F) : A.Escapes G F := by
  have tr := z.row_trace d A
  have neg := (tr.decide _ (A.fixed_internal G F)).resolve_left no
  have full := (z.row_mix_iff d A sf (z.model.test_not (A.fixed_internal G F))).mp neg
  apply z.model.row_ae_mono full
  intro r miss v _
  let x := A.draws.eval r
  rcases tr.decide _ (Ops.Model.ArrayData.level_internal x F G v) with atom|away
  · obtain ⟨t,bad,hit⟩ := z.model.fiber_point (z.model.ae_meet A.subset miss atom)
    apply False.elim
    apply bad
    apply z.model.row_ae_mono atom
    intro u ok w hw
    obtain rfl := z.model.app_unique fg hit hw
    let y := A.draws.eval t
    let b := A.draws.eval u
    have e : z.model.hybrid F (z.model.hybrid F x y) b = z.model.hybrid F x b := by
      apply (z.model.hybrid_eq _ _ _ _).mp
      intro i l
      rw [z.model.hybrid_spec F _ _ i l,z.model.hybrid_spec F x y i l]
      by_cases a : z.ops.E i F <;> simp [a]
    exact e.symm ▸ ok
  · exact away

end ZFAD
end IU872.ZF

