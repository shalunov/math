import NeemanFibreStage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X P H j f B K F κ Λ : M.obj}

def RangeOf (M : ZFCModel.{0}) (j X H : M.obj) :=
  ∀ x, M.mem x H ↔ ∃ y, M.mem y X ∧ M.app j y = x

theorem all_lists_below (c : HasLists M X X) (s : M.sub B X) : HasLists M X B :=
  fun f m => c f ⟨m.1,fun _ w => ⟨s _ (m.2 _ w).1,(m.2 _ w).2⟩⟩

theorem pull_list (e : Elementary M X P j) (h : FiniteCore M X) (t : M.isTrans P)
    (fixw : ∀ i, M.mem i M.omega → M.app j i = i)
    (r : RangeOf M j X H) (cl : HasLists M H H) : HasLists M X X := by
  intro f m
  obtain ⟨_,p⟩ := M.cartesian M.omega P
  obtain ⟨g,v,_,u⟩ := internal_compose_graph m e.1 p
  have row i (iw : M.mem i M.omega) : M.app g i = M.app j (M.app f i) :=
    map_at v ((u _ _).mpr ⟨_,(m.2 i iw).2,(e.1.2 _ (m.2 i iw).1).2⟩)
  have mh : M.Map g M.omega H := ⟨v.1,fun i iw =>
    ⟨(r _).mpr ⟨_,(m.2 i iw).1,(row i iw).symm⟩,(v.2 _ iw).2⟩⟩
  obtain ⟨y,yx,yg⟩ := (r _).mp (cl _ mh)
  have pair i (iw : M.mem i M.omega) :=
    h.ordered (h.trans _ h.nat _ iw) (m.2 i iw).1
  have eq : f = y := by
    apply M.laws.ext
    intro z
    constructor
    · intro zf
      obtain ⟨i,iw,rfl⟩ := m.1 _ zf
      apply (e.mem_iff (pair i iw) yx).mp
      rw [e.ordered h.trans t (pair i iw),fixw _ iw,←row i iw,yg]
      exact (v.2 _ iw).2
    intro zy
    have zx := h.trans _ yx _ zy
    have jz := (e.mem_iff zx yx).mpr zy
    rw [yg] at jz
    obtain ⟨i,iw,vz⟩ := v.1 _ jz
    have eq : z = M.ordered i (M.app f i) := by
      apply e.2.1 _ _ zx (pair i iw)
      rw [e.ordered h.trans t (pair i iw),fixw _ iw,←row i iw]
      exact vz
    exact eq.symm ▸ (m.2 _ iw).2
  exact eq.symm ▸ yx

theorem lists_fiber (loc : FiniteCore M X) (b : Bounds M X) (cl : HasLists M X X)
    (xl : M.mem Λ X) (xk : M.mem K X) (table : Cylinders M κ Λ F K)
    (cc : StageComplete M X κ Λ K) : PairFiber M κ Λ F := by
  obtain ⟨U,ux,k,t⟩ := b _ xk
  exact cylinder_fiber table (complete_at_table cc ux t k
    (all_lists_below cl (loc.trans _ ux)) (all_lists_below cl (loc.trans _ xl)))

end IU13B1.Neeman
