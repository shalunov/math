import Lipecki.Restriction
open Set Filter Topology
noncomputable section
namespace Lipecki
open MeasureTheory TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {q : C(Y,X)} {s : C(X,Y)} {μ : Charge X} {ν τ σ : Charge Y} {x : X}

theorem full_inter (h : IsLift q (dirac x) ν) {U V : Clopens Y}
    (a : ν (flag U) = 1) (b : ν (flag V) = 1) : ν (flag (U ⊓ V)) = 1 := by
  have e : ν (flag Uᶜ) = 0 := by rw [mass_compl h,a,sub_self]
  rw [←b]
  apply h.1.equal_of_bound _ e
  intro z
  by_cases u : z ∈ U
  · rw [flag_zero (U:=Uᶜ) (fun t => t u)]
    by_cases v : z ∈ V
    · rw [flag_one (U:=U ⊓ V) ⟨u,v⟩,flag_one v,sub_self,abs_zero]
    rw [flag_zero (U:=U ⊓ V) (fun t => v t.2),flag_zero v,sub_self,abs_zero]
  rw [flag_one (U:=Uᶜ) u,flag_zero (U:=U ⊓ V) (fun t => u t.1),zero_sub,abs_neg,
    abs_of_nonneg (flag_nonneg V z)]
  exact flag_le_one V z

theorem full_nonempty {U : Clopens Y} (u : ν (flag U) = 1) :
    (U : Set Y).Nonempty := by
  by_contra h
  have e : flag U = 0 := by
    ext z
    exact flag_zero (U:=U) (fun a => h ⟨z,a⟩)
  rw [e,map_zero] at u
  exact zero_ne_one u

theorem full_point [CompactSpace Y] (h : IsLift q (dirac x) ν) :
    ∃ y : Y, ∀ U : Clopens Y, ν (flag U) = 1 → y ∈ U := by
  classical
  let ι := {U : Clopens Y // ν (flag U) = 1}
  let closed : ι → Set Y := fun a => a.1
  have hfin (t : Finset ι) : ∃ U : Clopens Y,
      ν (flag U) = 1 ∧ (U : Set Y) ⊆ ⋂ i ∈ t, closed i := by
    induction t using Finset.induction_on with
    | empty =>
        refine ⟨⊤,?_,by simp⟩
        have e : flag (⊤ : Clopens Y) = 1 := by
          ext z
          exact flag_one (U:=⊤) (mem_univ _)
        rw [e]
        exact h.extends.mass
    | @insert i t _ ih =>
        obtain ⟨U,a,b⟩ := ih
        refine ⟨i.val ⊓ U,full_inter h i.property a,?_⟩
        intro y hy
        apply mem_iInter.mpr
        intro j
        apply mem_iInter.mpr
        intro l
        rcases Finset.mem_insert.mp l with rfl|w
        · exact hy.1
        exact mem_iInter₂.mp (b hy.2) j w
  obtain ⟨z,_,g⟩ := isCompact_univ.inter_iInter_nonempty closed
    (fun i => i.1.isClopen.1) (fun t => by
      obtain ⟨U,a,b⟩ := hfin t
      obtain ⟨y,w⟩ := full_nonempty a
      exact ⟨y,mem_univ _,b w⟩)
  exact ⟨z,fun U a => mem_iInter.mp g (⟨U,a⟩ : ι)⟩

theorem extreme_point [CompactSpace Y] (h : ExtremeLift q (dirac x) ν) :
    ∃ y : Y, ∀ U : Clopens Y, ν (flag U) = flag U y := by
  obtain ⟨y,w⟩ := full_point h.1
  refine ⟨y,fun U => ?_⟩
  rcases extreme_indicator h U with a|a
  · have t := w Uᶜ (by rw [mass_compl h.1,a,sub_zero])
    exact a.trans (flag_zero (U:=U) t).symm
  exact a.trans (flag_one (w _ a)).symm

theorem base_identified [TotallySeparatedSpace X] (h : IsLift q (dirac x) ν)
    {y : Y} (v : ∀ U : Clopens Y, ν (flag U) = flag U y) : q y = x := by
  by_contra e
  obtain ⟨U,u,b,c⟩ := totallySeparatedSpace_iff_exists_isClopen.mp
    (inferInstance : TotallySeparatedSpace X) e
  let V : Clopens X := ⟨U,u⟩
  let W : Clopens Y := ⟨q ⁻¹' U,u.preimage q.continuous⟩
  have t : flag W = (flag V).comp q := by
    ext z
    by_cases a : q z ∈ U
    · rw [ContinuousMap.comp_apply,flag_one (U:=W) a,flag_one (U:=V) a]
    rw [ContinuousMap.comp_apply,flag_zero (U:=W) a,flag_zero (U:=V) a]
  have w := v W
  rw [flag_one (U:=W) b,t,h.2,dirac_apply,flag_zero (U:=V) c] at w
  exact zero_ne_one w

end Lipecki
