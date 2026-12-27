import IU851Tables
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

attribute [local instance] IU845.Join.same

theorem Table.domain {f : M.obj} {v : M.obj → M.obj} (g : Table M f v) :
    ∃ D, ∀ A, M.mem A D ↔ IU845.Borel M.omega (C M) A := by
  obtain ⟨D,d⟩ := sep (M.power (C M)) (p:=fun A => ∃ y, M.atPair f A y)
    (by unfold Sets.atPair; fo)
  refine ⟨D,fun A => ?_⟩
  rw [d,M.power_spec,borel]
  exact ⟨fun ⟨_,y,e⟩ => ((table_iff g A y).mp e).1,
    fun a => ⟨a.1,_,(edge845 _ _ _).mp (g.get a)⟩⟩

theorem Table.law {f : M.obj} {v : M.obj → M.obj} (g : Table M f v) (r : Regular M v) :
    ProviderProb M f := by
  obtain ⟨D,d⟩ := g.domain
  have h (A) := (d A).trans (borel A)
  have G := g.typed r.good
  have top := g.get (borel_space M)
  rw [r.top] at top
  refine ⟨IU845.Join.lawIn (host M) (sameOmega M) d ?_ top (fun _ u => (one845 _ _).mp u),top⟩
  refine ⟨family_sigma h,IU845.Join.graph G d,?_,?_,?_,?_⟩
  · intro A a _ e
    obtain ⟨u,rfl⟩ := (g.eval _ _).mp e
    exact IU845.Join.finiteReal (r.good _ u)
  · intro A a z e
    obtain ⟨_,rfl⟩ := (g.eval _ _).mp e
    have q : A = M.empty := empty_eq z
    rw [q,r.bot]
    exact M.empty_spec
  · intro A B T a b t _ _ dis un ea eb et
    obtain ⟨u,rfl⟩ := (g.eval _ _).mp ea
    obtain ⟨w,rfl⟩ := (g.eval _ _).mp eb
    obtain ⟨l,rfl⟩ := (g.eval _ _).mp et
    have eq := M.ext T (cup M A B) (fun x => (un x).trans (mem_cup _ _ _).symm)
    subst T
    exact IU845.Join.toSum (r.good _ u) (r.good _ w) (r.good _ l) (r.add _ _ u w dis)
  intro s A a m i u e p
  obtain ⟨_,rfl⟩ := (g.eval _ _).mp e
  exact (r.cont _ _ ((maps_seq h).mp m) ((inc_seq h m).mp i)
    ((un_seq h m).mp u) p).trans (value_seq h g m).symm

theorem original_table {f : M.obj} (p : ProviderProb M f) : Table M f (read M f) := by
  intro t
  rw [(exact_graph.mp p.1.1).1]
  exact exists_congr fun A => and_congr_left' (borel A)

theorem original_regular {f : M.obj} (p : ProviderProb M f) : Regular M (read M f) := by
  have g := original_table p
  obtain ⟨D,d⟩ := g.domain
  have h (A) := (d A).trans (borel A)
  have t := IU845.Join.lawOut (host M) (sameOmega M) d (family_sigma h) p.1
  refine ⟨fun _ a => (typed p.1.1 (g.get a)).2.1,
    (typed p.1.1 (zero845 p)).2.2,(typed p.1.1 p.2).2.2,?_,?_⟩
  · intro A B a b dis
    exact p.1.2.2.1 A B _ _ _ _ dis (mem_cup A B) (g.get a) (g.get b) (g.get (borel_union a b))
  intro s A m i u k
  have a := borel_join m u
  have q := (maps_seq h).mpr m
  exact (t.2.2.2.2.2 s A _ q ((inc_seq h q).mpr i) ((un_seq h q).mpr u)
    (g.get a) k).trans (value_seq h g q)

end IU851.Join
