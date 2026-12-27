import IU862Escape
import IU881Obstacle

/-! Singleton input for the strict-predecessor client. All observations
are exact internal graph evaluations on the same Turing quotient. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Client
open IU862.Native.Bridge IU881.Freeze
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

theorem same_degrees (M : Model.{u}) : Deg M = IU881.degrees M :=
  M.ext _ _ fun d => (deg_spec d).trans (IU881.mem_degrees d).symm

theorem native_slice_map {f : M.obj} (g : Maps M (Deg M) (Deg M) f) :
    IU881.Maps M (IU881.degrees M) (IU881.degrees M) f := by
  rw [← same_degrees]
  exact g

/-- There is one graph on all model tapes, with actual degree output. -/
theorem translated_graph {f : M.obj} (g : Maps M (Deg M) (Deg M) f) (p : Real M) :
    ∃ K, Maps M (C M) (Deg M) K ∧
      ∀ x : Real M, read M K x.v = read M f (degree (join p x)) := by
  obtain ⟨K,t,h⟩ := IU882.realize (C M) (Deg M) (fun x => obs f p (view M x))
    (obsV f (RV.const p) (RV.view (V.root M)))
    (fun _ _ => g.2 _ ((deg_spec _).mpr ⟨_,rfl⟩))
  refine ⟨K,t,fun x => ?_⟩
  rw [h _ ((C_spec _).mpr ⟨x,rfl⟩),view_eq]
  rfl

/-- Only the generic singleton obstruction is left to the §8.8.1 provider. -/
theorem constant_on_slice (ad : AD M) (nf : ¬ failureCode M)
    {f : M.obj} (g : Maps M (Deg M) (Deg M) f) (p : Real M)
    (miss : ∀ y, TLe p y → ¬ Below M (degree y) (read M f (degree y))) :
    ∃ d, M.mem d (Deg M) ∧ IU881.Fair M (fun x => obs f p x = d) := by
  obtain ⟨K,m,k⟩ := translated_graph g p
  have ex : ∃ d, IU881.Fair M (fun x => read M K x.v = d) := by
    apply byContradiction
    intro no
    apply nf
    apply (code_equiv ad).mp
    refine ⟨p,f,native_slice_map g,fun t h => no ⟨t,?_⟩,?_⟩
    · exact h.mono fun x e => (k x).trans e
    · exact (IU881.fair_true M).mono fun y _ => miss _ (join_l p y)
  obtain ⟨d,h⟩ := ex
  obtain ⟨x,e⟩ := IU881.Freeze.realize h
  exact ⟨d,e ▸ m.2 _ ((C_spec _).mpr ⟨x,rfl⟩),h.mono fun y v => (k y).symm.trans v⟩

/-- The equality of the two translated outputs is a set of pairs in M. -/
theorem comparison_table (f : M.obj) (p : Real M) :
    ∃ B, M.sub B (IU881.cross M (C M) (C M)) ∧
      ∀ x y : Real M, M.atPair B x.v y.v ↔ obs f (join p x) y = obs f p x := by
  let x := RV.view (IU881.firstV (V.root M))
  let y := RV.view (IU881.secondV (V.root M))
  obtain ⟨B,e⟩ := sep (IU881.cross M (C M) (C M))
    ((obsV f (IU881.joinV (RV.const p) x) y).eq (obsV f (RV.const p) x))
  refine ⟨B,fun _ h => ((e _).mp h).1,fun r s => ?_⟩
  have h := IU881.in_cross ((C_spec _).mpr ⟨r,rfl⟩) ((C_spec _).mpr ⟨s,rfl⟩)
  rw [Sets.atPair,e,and_iff_right h,IU881.fst_pair,IU881.snd_pair,view_eq,view_eq]

def StableAt (f : M.obj) (x : Real M) :=
  IU881.Fair M fun y => obs f x y = read M f (degree x)

/-- Two fresh tapes. Their interleaving has the original law, and its front
half has that same law. Sectioning the coded comparison gives the identity
at the enlarged base without asserting it at the original base. -/
theorem stable_extensions (ad : AD M) {f d : M.obj} {p : Real M}
    (a : IU881.Fair M fun x => obs f p x = d) :
    IU881.Fair M (fun x => StableAt f (join p x)) := by
  obtain ⟨B,_,b⟩ := comparison_table f p
  have j : joint (fun x y => M.mem (M.ordered x.v y.v) B) := by
    apply (a.inter (first_full a)).mono
    intro z hz
    apply (b _ _).mpr
    rw [obs_assoc,join_tapes]
    exact hz.1.trans hz.2.symm
  apply (internal_sections ad B j).mono
  exact fun x h => h.mono fun y e => (b x y).mp e

end IU862.Client
end
