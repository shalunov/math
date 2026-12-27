import IU11122OffAtomHull

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S c η Z h f F A B T N' D E R H K u v w x y z g n : V.obj}

/-- One measurable source patch, retaining the probability graph
of the symbol, its exact point atoms and the target null set. -/
structure SymbolPatch (V : ZFCModel.{0}) (X b μ S c Z f B D : V.obj) : Prop where
  small : V.AtMost B V.omega
  atoms_event : V.mem B c
  event : V.mem D b
  zero : V.app μ D = V.empty
  law : ∃ η H, Probability V.toSets S c η ∧ PushLaw V X b μ c f η ∧
    (∀ z, V.mem z B ↔ V.mem z S ∧ V.app η (V.singleton z) ≠ V.empty) ∧
    V.mem H c ∧ V.app η H = V.empty ∧ Disjoint V.toSets H B ∧
    (∀ z, V.mem z Z → ¬ V.mem z B → V.mem z H) ∧ Pre V.toSets X f H D

theorem symbol_patch (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (sub : V.sub Z S) (null : UniversallyNullOn V S c Z)
    (pr : Probability V.toSets X b μ) (mf : Meas V.toSets X b S c f) :
    ∃ B D, SymbolPatch V X b μ S c Z f B D := by
  obtain ⟨η,pη,pl⟩ := push_probability pr rc.1 mf
  obtain ⟨B,H,atoms,small,mb,mh,zh,dis,encl⟩ := off_atom_hull hs rc sub null pη
  obtain ⟨D,md,pre⟩ := mf.2 _ mh
  exact ⟨B,D,small,mb,md,(pl _ _ mh md pre).symm.trans zh,
    η,H,pη,pl,atoms,mh,zh,dis,encl,pre⟩

theorem symbol_retained (row : SymbolPatch V X b μ S c Z f B D)
    (mx : V.mem x X) (out : ¬ V.mem x D) (mz : V.mem (V.app f x) Z) :
    V.mem (V.app f x) B := by
  obtain ⟨_,_,_,_,_,_,_,_,encl,pre⟩ := row.law
  exact Classical.byContradiction fun miss => out ((pre x).mpr ⟨mx,encl _ mz miss⟩)

/-- A literal fiber test using the singleton, its preimage and the
nonzero entry of the source probability graph. -/
def FiberAtoms (V : ZFCModel.{0}) (X b μ S f zero B : V.obj) :=
  ∀ z, V.mem z B ↔ V.mem z S ∧ ∃ a e t, (∀ y, V.mem y a ↔ y = z) ∧
    V.mem e b ∧ Pull V X f a e ∧ V.atPair μ e t ∧ t ≠ zero

theorem dFiberAtoms (V : ZFCModel.{0}) (X b μ S f nilIdx B : Nat) :
    V.D (fun s => FiberAtoms V (s X) (s b) (s μ) (s S) (s f) (s nilIdx) (s B)) := by
  unfold FiberAtoms Pull
  int16410

/-- The guarded test gives the same set for every actual pushforward
of this coordinate. It also works when B is empty. -/
theorem fiber_atoms_iff (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets X b μ)
    (mf : Meas V.toSets X b S c f) (pl : PushLaw V X b μ c f η) :
    FiberAtoms V X b μ S f V.empty B ↔
      ∀ z, V.mem z B ↔ V.mem z S ∧ V.app η (V.singleton z) ≠ V.empty := by
  obtain ⟨_,mμ⟩ := pr.2.1
  unfold FiberAtoms
  refine forall_congr' fun z => iff_congr Iff.rfl (and_congr_right fun mz => ?_)
  have ma := signed_singleton hs rc mz
  constructor
  · rintro ⟨a,e,t,one,me,pull,et,ne⟩
    have eq : a = V.singleton z := V.laws.ext _ _ fun y =>
      (one y).trans (Forcing.singleton_iff V.laws z y).symm
    subst a
    rw [pl _ _ ma me ((pull_iff mf.1).mp pull),map_at mμ et]
    exact ne
  intro ne
  obtain ⟨e,me,pre⟩ := mf.2 _ ma
  rw [pl _ _ ma me pre] at ne
  exact ⟨_,e,_,Forcing.singleton_iff V.laws z,me,(pull_iff mf.1).mpr pre,(mμ.2 _ me).2,ne⟩

end
end IU11122
