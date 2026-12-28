import IU4101FusionAssembly

open IU16410 IU823FO IU4101ADRecoding IU311Internal Classical
open IU4101RectangleGuard IU4101AlignedCore IU4101LookupPoolAlignment
open IU4101DualSuccessorPlacement IU4101CanonicalRawPoint IU4101Fusion
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

/-- Interleave the two banks in the model, retaining every original
row and its finite-mark section for each bank separately. -/
theorem interleaveBoardTests {Q G : M.obj}
    (old : Tests M M.omega M.empty Q) (extra : Tests M M.omega M.empty G) :
    ∃ R, Tests M M.omega M.empty R ∧
      (∀ j : N M, read M R (cp 0 j).v = read M Q j.v) ∧
      (∀ j : N M, read M R (cp 1 j).v = read M G j.v) ∧
      ∀ P, RawGoodSections M M.omega R P →
        RawGoodSections M M.omega Q P ∧ RawGoodSections M M.omega G P := by
  let cell := fun k : N M => if lo k = 0 then read M Q (hi k).v else read M G (hi k).v
  let k := Num.norm (V.root M)
  have defn : V (base M) (fun x => cell (asN M x)) :=
    V.ite (k.lo.eq (Num.const 0)) ((V.const Q).rd k.hi.v) ((V.const G).rd k.hi.v)
  obtain ⟨R,g,get⟩ := map_exists M.omega defn
  have at' (i : N M) : read M R i.v = cell i := by
    have r := get _ i.ok
    rwa [asN_v] at r
  have first (j : N M) : read M R (cp 0 j).v = read M Q j.v := by
    rw [at']
    unfold cell
    rw [lo_cp,hi_cp,ite_eq_left rfl]
  have second (j : N M) : read M R (cp 1 j).v = read M G j.v := by
    rw [at']
    unfold cell
    rw [lo_cp,hi_cp,ite_eq_right nz]
  refine ⟨R,⟨g,?_⟩,first,second,?_⟩
  · intro i
    rw [at']
    unfold cell
    split
    · exact old.2 _
    exact extra.2 _
  intro P sections
  constructor
  · intro a x small aw ax pool inj j
    have h := sections a x small aw ax pool inj (cp 0 j)
    rwa [first] at h
  intro a x small aw ax pool inj j
  have h := sections a x small aw ax pool inj (cp 1 j)
  rwa [second] at h

/-- The original signed Core bank remains in the batch. The same aligned
pool has good sections for the additional board bank. -/
theorem boardBatch (s : Setting M) {D₀ G : M.obj}
    (core : IU4101.Core M.omega s.P.X s.R D₀) (extra : Tests M M.omega M.empty G) :
    ∃ h : Batch M, Actual s h D₀ ∧ RawGoodSections M M.omega G (IU4101LookupPoolAlignment.Aligned h.p) := by
  obtain ⟨U,Q,bank⟩ := actual_row_bank s.P s.basis s.za s.zero s.chart s.dense core
  obtain ⟨R,tests,_,_,split⟩ := interleaveBoardTests bank.tests extra
  obtain ⟨ι,_,hi⟩ := map_exists M.omega (V.root M)
  have id' (a : M.obj) (h : M.mem a M.omega) : read M ι a = a := hi a h
  obtain ⟨p,K,_,pool,sections⟩ := actual_raw_good_sections
    (fun j k jh kh eq => (id' j jh).symm.trans (eq.trans (id' k kh)))
    (fun j h => (id' j h).symm ▸ h) tests
  obtain ⟨raw,located⟩ := aligned_raw pool.raw
  obtain ⟨old,new'⟩ := split _ (aligned_good_sections sections)
  obtain ⟨table,lookup⟩ := shared_lookup_exists M
  obtain ⟨F,g,f⟩ := actual_canonical_point (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E)
    raw table s.trees s.zero s.allocation
  exact ⟨⟨U,Q,p,K,table,F⟩,⟨bank,raw,located,old,lookup,g,f⟩,new'⟩

#print axioms interleaveBoardTests
#print axioms boardBatch
end IU4102.Native
