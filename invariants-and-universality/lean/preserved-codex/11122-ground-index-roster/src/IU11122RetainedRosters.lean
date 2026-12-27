import IU11122StoredIndices

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S β g E H K Z C I C₀ f h D U E' : V.obj}
variable {k z J W A π Q B ρ N O d α e R Y G M L T P x i n l : V.obj}

/-- A bounded target for the selected family. For empty k the only
possible value is the stored empty marker, never a map from omega to k. -/
def IndexTargets (V : ZFCModel.{0}) (k I U : V.obj) :=
  (k = V.empty → U = V.singleton V.empty) ∧
  (k ≠ V.empty → ∀ l, V.mem l U ↔ V.Map l V.omega I)

theorem index_targets (V : ZFCModel.{0}) (k I : V.obj) :
    ∃ U, IndexTargets V k I U := by
  by_cases empty : k = V.empty
  · exact ⟨_,fun _ => rfl,fun ne => (ne empty).elim⟩
  obtain ⟨U,space⟩ := V.map_space V.omega I
  exact ⟨U,fun eq => (empty eq).elim,fun _ => space⟩

def ReadList (V : ZFCModel.{0}) (W x l : V.obj) :=
  ∃ w a r u, V.atPair W x w ∧ w = V.ordered a u ∧ u = V.ordered l r

theorem dReadList (V : ZFCModel.{0}) (W x l : Nat) :
    V.D (fun s => ReadList V (s W) (s x) (s l)) := by
  unfold ReadList
  int16410

/-- One genuine graph on E'. Every value is identified directly in W.
The two branches distinguish dummy data from maps into I. -/
structure RetainedRosters (V : ZFCModel.{0}) (k S z W A N E' I C₀ h U D : V.obj) : Prop where
  target : IndexTargets V k I U
  family : V.Map D E' U
  stored : ∀ x, V.mem x E' → StoredIndices V k S z W A N x (V.app D x)
  dummy : k = V.empty → I = V.empty ∧ C₀ = V.empty ∧ ∀ x, V.mem x E' →
    V.app D x = V.empty ∧ ∀ n, V.mem n V.omega → ZeroCut V (V.app (V.app N x) n)
  active : k ≠ V.empty → ∀ x, V.mem x E' → RestrictedRow V I C₀ z h N x (V.app D x)
  vacant : k ≠ V.empty → I = V.empty → E' = V.empty

theorem retained_rosters (cm : CodeMap V k X J L T W P A)
    (sc : SymbolChart V k S z X J W A π Q B ρ N O K d α β e R)
    (res : IndexRestriction V k z C I C₀ f h) (sub : V.sub E' X)
    (keep : ∀ x, V.mem x E' → ∀ n, V.mem n V.omega → V.mem (V.app (V.app N x) n) C) :
    ∃ U D, RetainedRosters V k S z W A N E' I C₀ h U D := by
  obtain ⟨_,mw⟩ := cm.1
  obtain ⟨U,tar⟩ := index_targets V k I
  obtain ⟨r,rel⟩ := V.relate E' U (V.env W) (fun s => ReadList V (s 2) (s 0) (s 1))
    (dReadList V 5 0 1)
  change V.Rel E' U r (ReadList V W) at rel
  obtain ⟨D,md,sel⟩ := select rel (by
    intro x mx
    have xx := sub _ mx
    obtain ⟨l,row⟩ := stored_indices cm sc xx
    obtain ⟨t,_,pair,_⟩ := row.1
    refine ⟨l,?_,_,_,t,_,(mw.2 _ xx).2,pair,rfl⟩
    by_cases empty : k = V.empty
    · rw [tar.1 empty]
      exact (Forcing.singleton_iff V.laws _ _).mpr (stored_indices_empty row empty).1
    exact (tar.2 empty _).mpr (restrict_stored_indices res row empty (keep x mx)).1)
  have read (x) (mx : V.mem x E') : StoredIndices V k S z W A N x (V.app D x) := by
    obtain ⟨l,row⟩ := stored_indices cm sc (sub _ mx)
    obtain ⟨w,a,t,u,xw,pair,tail⟩ := sel x mx
    have decomp : V.app W x = V.ordered a (V.ordered (V.app D x) t) := by
      rw [map_at mw xw,pair,tail]
    rw [← row.2.2 _ _ _ decomp]
    exact row
  have active (ne : k ≠ V.empty) (x) (mx : V.mem x E') :=
    restrict_stored_indices res (read x mx) ne (keep _ mx)
  refine ⟨U,D,tar,md,read,?_,active,?_⟩
  · intro empty
    obtain ⟨ei,ec⟩ := empty_index_restriction res empty
    exact ⟨ei,ec,fun x mx => stored_indices_empty (read x mx) empty⟩
  intro ne ei
  apply empty_bound (V := V)
  intro x mx
  have mi := ((active ne x mx).1.2 _ V.laws.infinity.1.1).1
  rw [ei] at mi
  exact (V.laws.empty_spec _ mi).elim

end
end IU11122
