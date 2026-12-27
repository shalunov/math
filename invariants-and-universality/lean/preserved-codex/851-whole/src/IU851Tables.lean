import IU851Value
import IU845Generators
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

attribute [local instance] IU845.Join.same

def Table (M : Model.{u}) (f : M.obj) (v : M.obj → M.obj) :=
  ∀ t, M.mem t f ↔ ∃ A, Borel M A ∧ t = M.ordered A (v A)

theorem Table.eval {f : M.obj} {v : M.obj → M.obj} (g : Table M f v) (A y : M.obj) :
    IU845.At f A y ↔ Borel M A ∧ y = v A :=
  (edge845 _ _ _).trans (table_iff g A y)

theorem Table.get {f A : M.obj} {v : M.obj → M.obj} (g : Table M f v) (a : Borel M A) :
    IU845.At f A (v A) := (g.eval A _).mpr ⟨a,rfl⟩

theorem Table.readout {f A : M.obj} {v : M.obj → M.obj} (g : Table M f v) (a : Borel M A) :
    read M f A = v A := graph_read g a rfl

theorem Table.retag {f : M.obj} {v : M.obj → M.obj} (g : Table M f v) :
    Table M (recode M f) (fun A => swap M (v A)) := recoded_entries g

theorem Table.typed {f : M.obj} {v : M.obj → M.obj} (g : Table M f v)
    (t : ∀ A, Borel M A → IU845.Good (basis M) (v A)) :
    IU845.Graph f (IU845.Borel M.omega (C M)) (IU845.UnitCut M.omega) := by
  apply exact_graph.mpr
  constructor
  · intro z
    rw [g]
    apply exists_congr
    intro A
    rw [borel]
    exact and_congr_right fun a => by rw [g.readout a]
  intro A a
  have b := (borel _).mp a
  rw [g.readout b]
  exact t A b

structure Regular (M : Model.{u}) (v : M.obj → M.obj) : Prop where
  good : ∀ A, Borel M A → IU845.Good (basis M) (v A)
  bot : v M.empty = M.empty
  top : v (C M) = full M
  add : ∀ A B, Borel M A → Borel M B → IU845.Disjoint A B →
    IU845.CutSum M.omega (v A) (v B) (v (cup M A B))
  cont : ∀ s A, Seq M (Borel M) s → Increasing M s → Unites M s A →
    ∀ p, M.mem p (v A) ↔ ∃ i : N M, M.mem p (v (read M s i.v))

theorem borel_join {s A : M.obj} (g : Seq M (Borel M) s) (e : Unites M s A) :
    Borel M A := by
  constructor
  · intro x h
    obtain ⟨i,u⟩ := (e x).mp h
    exact (g.2 i).1 x u
  · exact fun D d => d.union s A ⟨g.1,fun i => (g.2 i).2 D d⟩ e

theorem family_sigma {D : M.obj} (d : ∀ A, M.mem A D ↔ Borel M A) :
    IU844.SigmaAlgebra M.omega (C M) D := by
  have c : CylSigma M D := by
    refine ⟨fun A a => (M.power_spec _ _).mpr ((d _).mp a).1,?_,?_,?_⟩
    · intro n r B t b
      exact (d _).mpr ⟨fun x h => ((b x).mp h).1,fun _ h => h.basic n r B t b⟩
    · exact fun _ h => (d _).mpr (borel_complement ((d _).mp h))
    · exact fun _ _ h e => (d _).mpr (borel_join ⟨h.1,fun i => (d _).mp (h.2 i)⟩ e)
  exact IU845.Join.sigmaOut (host M) ((sigma _).mp c).1

section
variable {D s A : M.obj} (d : ∀ A, M.mem A D ↔ Borel M A)
include d
theorem maps_seq : IU844.Maps s M.omega D ↔ Seq M (Borel M) s := by
  rw [←IU845.Join.maps,seq_map]
  exact and_congr_right fun _ => forall_congr' fun _ => d _

theorem inc_seq (g : IU844.Maps s M.omega D) :
    IU844.Increasing M.omega s ↔ Increasing M s := by
  have t := IU845.Join.asGraph (P:=Borel M) d g
  constructor
  · intro u i j h
    rcases h with e|l
    · rw [e]; exact fun _ b => b
    exact u _ _ _ _ l j.ok (at_read t i.ok) (at_read t j.ok)
  intro u i j a b l w h k
  rw [←(typed t h).2.2,←(typed t k).2.2]
  exact u ⟨i,(typed t h).1⟩ ⟨j,w⟩ (.inr l)

theorem un_seq (g : IU844.Maps s M.omega D) :
    IU844.SeqUnion M.omega s A ↔ Unites M s A := by
  have t := IU845.Join.asGraph (P:=Borel M) d g
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨i,B,w,h,k⟩
    exact ⟨⟨i,w⟩,(typed t h).2.2.symm ▸ k⟩
  · rintro ⟨i,k⟩
    exact ⟨_,_,i.ok,at_read t i.ok,k⟩

theorem value_seq {f p : M.obj} {v : M.obj → M.obj} (t : Table M f v)
    (g : IU844.Maps s M.omega D) :
    (∃ i a b, M.mem i M.omega ∧ IU844.App s i a ∧ IU844.App f a b ∧ M.mem p b) ↔
    ∃ i : N M, M.mem p (v (read M s i.v)) := by
  have u := IU845.Join.asGraph (P:=Borel M) d g
  constructor
  · rintro ⟨i,a,b,w,h,k,l⟩
    obtain ⟨_,rfl⟩ := (t.eval _ _).mp k
    rw [←(typed u h).2.2] at l
    exact ⟨⟨i,w⟩,l⟩
  · rintro ⟨i,k⟩
    exact ⟨_,_,_,i.ok,at_read u i.ok,t.get ((maps_seq d).mp g |>.2 i),k⟩
end

end IU851.Join
