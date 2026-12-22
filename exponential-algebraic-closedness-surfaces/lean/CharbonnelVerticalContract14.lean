module
public import CharbonnelCellAlgebra14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
variable {P:Family} {p n:ℕ} {J:Type}

def graph (U:Set (Space n)) (h:Space n→ℝ):Set (Space (n+1)) := (fun x=>Local.put (h x) x) '' U

/-- Local sorting returns true ordered continuous graphs and ordinary open
connected bands, with no sign statement about the graphs assumed. -/
def Sliced (P:Family) (U:Set (Space n)) (X:J→Set (Space (n+1))) : Prop :=
  ∃k:ℕ,∃V:Fin k→Set (Space (n+1)),cyl U=⋃i,V i ∧ ∀i,P _ (V i) ∧
    ((IsOpen (V i) ∧ IsPreconnected (V i) ∧ ∀j,Disjoint (V i) (frontier (X j))) ∨
      ∃ h:Space n→ℝ,ContinuousOn h U ∧ V i=graph U h)

def VerticalStep (P:Family) (n:ℕ) := ∀ (J:Type) [Fintype J] (X:J→Set (Space (n+1))),
    (∀j,P _ (X j)) → ∃k:ℕ,∃B:Fin k→Set (Space n),(∀i,P _ (B i)) ∧
    ∀U:Set (Space n), P _ U → IsOpen U → IsPreconnected U → Match U B → Sliced P U X

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
end
