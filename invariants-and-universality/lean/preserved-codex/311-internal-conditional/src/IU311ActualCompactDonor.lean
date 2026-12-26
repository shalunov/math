import IU311InternalShapeSpools
import IU622Mycielski

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800

theorem native_cantor_exists (M : Model.{u}) : ∃ C, IU622F.CantorDomain M C := by
  have hv : V (base M) (fun x => IU622F.cantor (view M x)) :=
    (RV.view (V.root M)).bit.graph
  obtain ⟨C,hC⟩ := IU823FO.replace (Cantor M) hv
  refine ⟨C,fun x => ?_⟩
  rw [hC]
  constructor
  · rintro ⟨z,_,rfl⟩
    exact IU622F.cantor_ok (view M z)
  · intro hx
    let r := IU622F.realOf M x
    refine ⟨r.v,(real_iff M _).mpr ⟨r,rfl⟩,?_⟩
    rw [view_eq,IU622F.cantor_real hx]

theorem same_model_cantor_copy {C P : M.obj} (hc : IU622F.CantorDomain M C)
    (h : IU622.CantorCopy (IU622F.native M) C P) :
    ∃ F, EmbedsCantor M F ∧ ∀ x, M.mem x (Cantor M) →
      M.mem (IU622F.cantor (view M (read M F x))) P := by
  obtain ⟨f,⟨mf,inj,cont⟩,im⟩ := h
  let exp (x : M.obj) := IU622F.realOf M (read M f (IU622F.cantor (view M x)))
  have v (x : M.obj) (hx : M.mem x (Cantor M)) : M.mem (IU622F.cantor (view M x)) C :=
    (hc _).mpr (IU622F.cantor_ok _)
  have fr (x : M.obj) (hx : M.mem x (Cantor M)) :
    (IU622F.native M).Map (read M f (IU622F.cantor (view M x))) M.omega M.two :=
    (hc _).mp (mf.2 _ (v x hx)).1
  have property (x : M.obj) (hx : M.mem x (Cantor M)) :
      IU622F.cantor (exp x) = read M f (IU622F.cantor (view M x)) :=
    IU622F.cantor_real (fr x hx)
  have exDef : RV (base M) exp := by
    unfold exp IU622F.realOf
    apply FnV.tape
    unfold FnV
    apply Num.val _ (Num.norm (V.last _))
    apply (V.const f).rd
    exact (RV.view (V.root M).up).bit.graph
  obtain ⟨F,fo,fv⟩ := map_exists (Cantor M) exDef.v
  refine ⟨F,⟨fo,?_,?_,?_⟩,?_⟩
  · intro x y hx hy eq
    rw [fv x hx,fv y hy] at eq
    have ex : exp x = exp y := Real.ext eq
    have m := inj _ _ (v x hx) (v y hy) ((property x hx).symm.trans ((congrArg IU622F.cantor ex).trans (property y hy)))
    obtain ⟨a,ea⟩ := (real_iff M x).mp hx
    obtain ⟨b,eb⟩ := (real_iff M y).mp hy
    rw [ea,eb,view_eq,view_eq] at m
    rw [ea,eb,← IU622F.real_cantor a,← IU622F.real_cantor b,m]
  · intro x hx
    rw [fv x hx]
    exact (real_iff M _).mpr ⟨exp x,rfl⟩
  · intro x hx n
    obtain ⟨j,hj,cc⟩ := cont (IU622F.cantor (view M x)) (v x hx) n.v n.ok
    refine ⟨⟨j,hj⟩,fun y hy h i hi => ?_⟩
    obtain ⟨a,ea⟩ := (real_iff M x).mp hx
    obtain ⟨b,eb⟩ := (real_iff M y).mp hy
    have ab : IU622.Agree (IU622F.native M) (IU622F.cantor (view M x))
        (IU622F.cantor (view M y)) j := by
      apply (IU622F.agree_bits ⟨j,hj⟩).mpr
      intro k hk
      have e := h k hk
      rw [ea,eb] at e
      rw [ea,eb,view_eq,view_eq]
      unfold bit
      simp only [e]
    have eq := cc _ (v y hy) ab
    change IU622.Agree _ (read M f (IU622F.cantor (view M x)))
      (read M f (IU622F.cantor (view M y))) n.v at eq
    rw [← property x hx,← property y hy] at eq
    have be := (IU622F.agree_bits n).mp eq i hi
    rw [fv x hx,fv y hy]
    exact (IU821FO.bit_one.symm.trans (be ▸ Iff.rfl)).trans IU821FO.bit_one
  · intro x hx
    rw [fv x hx,view_eq,property x hx]
    exact (im _).mpr ⟨_,v x hx,rfl⟩

theorem actual_all_arity_compact_donor {W : M.obj} (h : IU622F.Dense (M:=M) W) :
    ∃ P F, EmbedsCantor M F ∧
      (∀ x, M.mem x (Cantor M) → M.mem (IU622F.cantor (view M (read M F x))) P) ∧
      IU622F.Generic M W P := by
  obtain ⟨C,hC⟩ := native_cantor_exists M
  obtain ⟨P,hP,g⟩ := IU622F.mycielski hC h
  obtain ⟨F,ef,e⟩ := same_model_cantor_copy hC hP
  exact ⟨P,F,ef,e,g⟩

end IU311Internal

#print axioms IU311Internal.actual_all_arity_compact_donor
