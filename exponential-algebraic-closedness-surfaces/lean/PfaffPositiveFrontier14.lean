module
public import PfaffFrontierBank14
public import CharbonnelEnvelope14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.Generic14
open Many14 Charbonnel
variable {I:Type} {d m n:ℕ}

theorem raw_description [Fintype I] (e:Fin m→Bool) (j:Fin m→Fin d) (o:Fin n→Fin d)
    {D:(I→ℝ)→Set (Space (d+m))} (hd:Format false D) :
    Description (I→ℝ) (rawSet e j o D) := by
  let R:=fun (_:Fin 0→ℝ) (x:Space d) (y:Space n)=>x∘o=y
  have h:Semirel R:=by
    intro α U q x y hq hx hy
    exact (Form.all _ (fun i=>Uniform.eq (hx (o i)) (hy i))).congr (fun _=>funext_iff.symm)
  exact Description.rel h (Description.bank hd e j id) (fun _=>0)

/-- Single fixed positive family in the output space of every compact
existential capsule. Besides boundary containment the envelope is a subset of
the actual projection, and nowhere dense for every free parameter. -/
theorem capsule_frontier [Fintype I] (C:Capsule I n) :
    ∃D:(Option I→ℝ)→Set (Space (C.width+C.arity)),Format false D ∧
      let E:=rawSet C.tags C.axis C.out D
      Description (Option I→ℝ) E ∧ ∀q,E q⊆C.set q ∧ IsNowhereDense (E q) ∧ frontier (C.set q)⊆E q := by
  obtain ⟨D,hd,H⟩:=frontier_bank C.tags C.axis C.out C.format
  obtain ⟨C',ex⟩:=raw_capsule C.tags C.axis hd C.out
  exact ⟨D,hd,raw_description _ _ _ hd,fun q=>⟨(H q).1,
    exhausted_nowhere ex q (H q).2.1,(H q).2.2 (C.cp q).isClosed⟩⟩

/-- Genuine closed nowhere dense positive envelope for every Hausdorff limit
and increasing union represented by any original compact existential capsule. -/
theorem positive_frontier [Fintype I] (C:Capsule I n) :
    ∃E:(Option I→ℝ)→Set (Space n),Description (Option I→ℝ) E ∧
    (∀q,IsNowhereDense (E q)) ∧ ∀S,Obtained C.set S →
    ∃D:Set (Space n),Obtained (fun t:(Option I→ℝ)×ℝ=>E t.1∩closedBall (0:Space n) t.2) D ∧
      IsClosed D ∧ IsNowhereDense D ∧ frontier S⊆D := by
  obtain ⟨D,_,descr,H⟩:=capsule_frontier C
  exact ⟨_,descr,fun q=>(H q).2.1,fun _ O=>positive_envelope descr.cuts (fun q=>(H q).2.1) (fun q=>(H q).2.2) O⟩

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
end
