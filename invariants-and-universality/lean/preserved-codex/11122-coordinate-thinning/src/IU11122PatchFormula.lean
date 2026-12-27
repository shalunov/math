import IU11122SymbolPatch

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S c η Z h f F A B T N' D E R H K u v w x y z g n : V.obj}

/-- The only data chosen in a row are the atom set and a measurable
patch. The zero constant is passed explicitly to the formula. -/
def PatchFormula (V : ZFCModel.{0}) (X b μ S c Z f zero B D : V.obj) :=
  FiberAtoms V X b μ S f zero B ∧ V.mem D b ∧ V.atPair μ D zero ∧
  ∃ H, V.mem H c ∧ Disjoint V.toSets H B ∧
    (∀ z, V.mem z Z → ¬ V.mem z B → V.mem z H) ∧ Pull V X f H D

theorem dPatchFormula (V : ZFCModel.{0}) (X b μ S c Z f nilIdx B D : Nat) :
    V.D (fun s => PatchFormula V (s X) (s b) (s μ) (s S) (s c) (s Z) (s f)
      (s nilIdx) (s B) (s D)) := by
  unfold PatchFormula IU11121.Disjoint Pull FiberAtoms
  int16410

/-- Rebuild the semantic specification after selection. Countability
is recovered by extensionality against the exact pushforward atom set. -/
theorem patch_formula_iff (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets X b μ)
    (mf : Meas V.toSets X b S c f) :
    PatchFormula V X b μ S c Z f V.empty B D ↔ SymbolPatch V X b μ S c Z f B D := by
  obtain ⟨_,mμ⟩ := pr.2.1
  constructor
  · rintro ⟨fibers,md,entry,H,mh,dis,encl,pull⟩
    obtain ⟨η,pη,pl⟩ := push_probability pr rc.1 mf
    have atoms := (fiber_atoms_iff hs rc pr mf pl).mp fibers
    obtain ⟨B',_,test,small,mb,_⟩ := point_atom_events hs rc pη
    have eq : B' = B := V.laws.ext _ _ fun z => (test z).trans (atoms z).symm
    subst B'
    have zd := map_at mμ entry
    have pre := (pull_iff mf.1).mp pull
    exact ⟨small,mb,md,zd,η,H,pη,pl,atoms,mh,(pl _ _ mh md pre).trans zd,dis,encl,pre⟩
  intro row
  obtain ⟨_,H,_,pl,atoms,mh,_,dis,encl,pre⟩ := row.law
  have entry := (mμ.2 _ row.event).2
  rw [row.zero] at entry
  exact ⟨(fiber_atoms_iff hs rc pr mf pl).mpr atoms,row.event,entry,
    H,mh,dis,encl,(pull_iff mf.1).mpr pre⟩

/-- One membership formula on an index and an ordered pair. -/
def PatchPair (V : ZFCModel.{0}) (F X b μ S c Z zero n w : V.obj) :=
  ∃ f B D, V.atPair F n f ∧ w = V.ordered B D ∧ PatchFormula V X b μ S c Z f zero B D

theorem dPatchPair (V : ZFCModel.{0}) (F X b μ S c Z nilIdx n w : Nat) :
    V.D (fun s => PatchPair V (s F) (s X) (s b) (s μ) (s S) (s c) (s Z)
      (s nilIdx) (s n) (s w)) := by
  unfold PatchPair
  apply D.some
  apply D.some
  apply D.some
  exact (D.atPair V (F+3) (n+3) 2).both ((D.orderedEq V (w+3) 1 0).both
    (dPatchFormula V (X+3) (b+3) (μ+3) (S+3) (c+3) (Z+3) 2 (nilIdx+3) 1 0))

end
end IU11122
