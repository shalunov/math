import IU862LawDefinition

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

open IU821FO (entry entryD real_choice ChoiceDef)

/-- Real choice is invoked only on codes of probability graphs. The inverse
is forced by equality on cylinders. No representatives of degrees are selected. -/
theorem choose_graphs (ad : AD M) {W : M.obj}
    (w : Maps M M.omega (M.power (M.power (Deg M))) W)
    (u : ∀ i : N M, Ultra M (Deg M) (read M W i.v))
    (r : ∀ i : N M, ∃ μ, BorelProbability M μ ∧ RowRepresentsDegreeLaw M μ (read M W i.v))
    (code : M.obj → Real M)
    (definable : ∀ {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj}, V A f → RV A (fun x => code (f x)))
    (inj : ∀ {μ ν}, BorelProbability M μ → BorelProbability M ν → code μ = code ν → μ = ν) :
    ∃ laws, GenuineRepresentingRows M laws W := by
  let P := fun (i : N M) (x : Real M) => ∃ μ, BorelProbability M μ ∧
    RowRepresentsDegreeLaw M μ (read M W i.v) ∧ (code μ).v = x.v
  have pd : ChoiceDef M P := by
    intro Γ A i x di dx
    unfold P
    apply D.ex
    exact (dProbability (V.last A)).and ((dRowLaw (V.last A) ((V.const W).rd di.v.up)).and
      ((definable (V.last A)).v.eq dx.v.up))
  have exists_code (i : N M) : ∃ x, P i x := by
    obtain ⟨μ,m,p⟩ := r i
    exact ⟨code μ,μ,m,p,rfl⟩
  obtain ⟨G,hG⟩ := real_choice ad pd exists_code
  let Decode := fun (i : N M) (μ : M.obj) =>
    BorelProbability M μ ∧ (code μ).v = (entry M G i).v
  let F := fun t => pick M.empty (Decode (asN M t))
  have dF : V (base M) F := by
    apply V.pick (r := fun t μ => Decode (asN M t) μ) (V.const M.empty)
    exact (dProbability (V.last _)).and ((definable (V.last _)).v.eq
      (entryD (V.const G) (Num.norm (V.root M)).up).v)
  have good (i : N M) : BorelProbability M (F i.v) ∧
      RowRepresentsDegreeLaw M (F i.v) (read M W i.v) := by
    obtain ⟨μ,m,p,e⟩ := hG i
    have eq : F i.v = μ := by
      unfold F
      rw [asN_v]
      exact pick_spec (p := Decode i) ⟨m,e⟩ (fun ν h => inj h.1 m (Real.ext (h.2.trans e.symm)))
    rw [eq]
    exact ⟨m,p⟩
  obtain ⟨laws,g,f⟩ := realize M.omega (MapSpace M (ActualBorel M) (NumberCuts M)) F dF
    (fun t ht => (mapSpace_spec _ _ _).mpr (good ⟨t,ht⟩).1.1)
  refine ⟨laws,g,w,fun i => ?_⟩
  rw [f _ i.ok]
  exact ⟨(good i).1,u i,(good i).2⟩

end IU862.Native.Bridge
end
