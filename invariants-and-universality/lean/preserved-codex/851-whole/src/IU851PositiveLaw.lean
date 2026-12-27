import IU851PositiveCuts
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge

theorem positive_zero {A : M.obj} (g : IU845.Good (basis M) A) (e : IU845.EmptySet A) :
    positivePart M A = M.empty :=
  (liftCut_zero_iff (positive_mem g)).mp ((portion_restore g).trans (empty_eq e))

theorem positive_sum {A B T : M.obj} (a : IU845.Good (basis M) A) (b : IU845.Good (basis M) B)
    (t : IU845.Good (basis M) T) (s : IU845.CutSum M.omega A B T) :
    positivePart M T = CutAdd M (positivePart M A) (positivePart M B) := by
  have ha := positive_mem a
  have hb := positive_mem b
  rcases s with ⟨z,rfl⟩|⟨z,rfl⟩|s
  · rw [cutAdd_comm ha hb,positive_zero a z,cut_add_zero hb]
  · rw [positive_zero b z,cut_add_zero ha]
  have d := IU845.CutSum.sumAt (.inr (.inr s)) a b s.1 s.2.1
  apply numerical_cut_ext (positive_mem t) (cutAdd_mem ha hb)
  intro q
  rw [portion t,cutAdd_has ha hb]
  constructor
  · intro e
    obtain ⟨x,y,u,v,w⟩ := (d _).mp e
    obtain ⟨i,h,l⟩ := positive_higher a u
    obtain ⟨j,k,r⟩ := positive_higher b v
    exact .inr (.inr ⟨i,j,(portion a i).mpr h,(portion b j).mpr k,
      (posRatio_sum _ _ _).mp (lt_trans w (add_lt_add l r))⟩)
  rintro (e|e|⟨i,j,h,k,l⟩)
  · exact IU845.Good.mon s.2.2.2.1 ((portion a q).mp e)
  · exact IU845.Good.mon s.2.2.2.2.1 ((portion b q).mp e)
  exact (d _).mpr ⟨_,_,(portion a i).mp h,(portion b j).mp k,(posRatio_sum _ _ _).mpr l⟩

def positiveLaw (M : Model.{u}) (f : M.obj) :=
  InternalGraph M (ActualBorel M) (fun A => positivePart M (read M f A))

theorem positive_graph (f : M.obj) : IU882.GraphOn M (ActualBorel M) (positiveLaw M f)
    (fun A => positivePart M (read M f A)) :=
  internal_graph_spec (vPositivePart ((V.const f).rd (V.root M)))

theorem positive_read (f : M.obj) {A : M.obj} (a : M.mem A (ActualBorel M)) :
    read M (positiveLaw M f) A = positivePart M (read M f A) :=
  IU882.at_read (positive_graph f) a

theorem positive_maps {f : M.obj} (p : ProviderProb M f) :
    IU882.Maps M (ActualBorel M) (NumberCuts M) (positiveLaw M f) :=
  maps_of_graph (positive_graph f) (fun _ a =>
    positive_mem ((original_regular p).good _ ((actual_borel _).mp a)))

theorem positive_prefix {f G : M.obj} (p : ProviderProb M f)
    (g : IU882.Maps M M.omega (ActualBorel M) G) (d : DisjointRoster M G)
    (n : N M) : positivePart M (read M f (PrefixUnion M G n)) =
      SumTo M (Values M (positiveLaw M f) G) n := by
  have m := original_regular p
  have l : IU882.Maps M M.omega (NumberCuts M) (Values M (positiveLaw M f) G) :=
    maps_of_graph (internal_graph_spec ((V.const _).rd ((V.const G).rd (V.root M))))
      (fun _ h => (positive_maps p).2 _ (g.2 _ h))
  apply D.ind (r:=fun j => positivePart M (read M f (PrefixUnion M G j)) =
    SumTo M (Values M (positiveLaw M f) G) j) _ _ _ n
  · let j := Num.norm (V.root M)
    exact (vPositivePart ((V.const f).rd (vPrefixUnion (V.const G) j))).eq (vSumTo (V.const _) j)
  · rw [prefixUnion_zero,m.bot,sumTo_zero l]
    exact positive_zero (empty_cut M) M.empty_spec
  intro j ih
  have a := (actual_borel _).mp (prefixUnion_borel g j)
  have b := (actual_borel _).mp (g.2 _ j.ok)
  have u : PrefixUnion M G (S j) = cup M (PrefixUnion M G j) (read M G j.v) :=
    M.ext _ _ fun x => (prefixUnion_succ G j b.1 x).trans (mem_cup _ _ x).symm
  have dis : IU845.Disjoint (PrefixUnion M G j) (read M G j.v) := by
    intro x e h
    obtain ⟨_,i,k,y⟩ := (prefixUnion_spec _ _ _).mp e
    exact d i j k x ⟨y,h⟩
  rw [u,positive_sum (m.good _ a) (m.good _ b) (m.good _ (borel_union a b)) (m.add _ _ a b dis),
    ih,sumTo_succ l,values_read,positive_read _ (g.2 _ j.ok)]

end IU851.Join
