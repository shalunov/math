import IU11122RationalOpenTrace

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S c K H R Q p L U M W A B F J t n m x : V.obj}

/-- The entire space of internal sequences of interval or padding tags. -/
def RecipeSpace (V : ZFCModel.{0}) (K R : V.obj) :=
  ∀ p, V.mem p R ↔ V.Map p V.omega K

theorem recipe_space (V : ZFCModel.{0}) (K : V.obj) : ∃ R, RecipeSpace V K R :=
  V.map_space V.omega K

/-- An event list and a witnessed union over the same internal omega. -/
def RawRecipeValue (V : ZFCModel.{0}) (K H c p U : V.obj) :=
  ∃ L, RawEventList V K H c p L ∧ CodedUnion V V.omega L U

theorem dRawRecipeValue (V : ZFCModel.{0}) (K H c p U : Nat) :
    V.D (fun z => RawRecipeValue V (z K) (z H) (z c) (z p) (z U)) := by
  unfold RawRecipeValue CodedUnion
  repeat' first | apply dRawEventList | apply D.atPair | apply D.atom | apply D.some |
    apply D.every | apply D.iff | apply D.both | apply liftatom | apply tIndex | apply tOmega

theorem recipe_value_iff (book : OpenBook V S c K H) :
    RawRecipeValue V K H c p U ↔ ∃ L, EventList V K H c p L ∧ UnionSeq V.toSets L U := by
  unfold RawRecipeValue
  refine exists_congr fun L => ?_
  rw [rawEventList_iff book]
  exact and_congr_right fun ls => union_iff (V := V) ls.2.1

theorem recipe_result_unique (el : EventList V K H c p L) (un : UnionSeq V.toSets L U)
    (em : EventList V K H c p M) (um : UnionSeq V.toSets M W) :
    L = M ∧ U = W := by
  have eq := V.map_ext el.2.1 em.2.1 fun i mi => (el.2.2 i mi).trans (em.2.2 i mi).symm
  subst M
  exact ⟨rfl,V.laws.ext U W fun x => (un x).trans (um x).symm⟩

/-- A single bounded graph for all recipes in this model. -/
structure RecipeEvaluator (V : ZFCModel.{0}) (S c K H R t : V.obj) : Prop where
  space : RecipeSpace V K R
  graph : V.Map t R c
  raw : ∀ p, V.mem p R → RawRecipeValue V K H c p (V.app t p)
  run : ∀ p, V.mem p R → ∃ L, OpenRecipeRun V S c K H p L (V.app t p)

theorem recipe_evaluator (rc : Rays V S c) (book : OpenBook V S c K H)
    (space : RecipeSpace V K R) : ∃ t, RecipeEvaluator V S c K H R t := by
  obtain ⟨r,rel⟩ := V.relate R c (push K (push H (V.env c)))
    (fun z => RawRecipeValue V (z 2) (z 3) (z 4) (z 0) (z 1))
    (dRawRecipeValue V 5 6 7 0 1)
  change V.Rel R c r (RawRecipeValue V K H c) at rel
  obtain ⟨t,mt,raw⟩ := select rel (by
    intro p mp
    obtain ⟨L,U,run⟩ := interpret_open_recipe rc book ((space _).mp mp)
    exact ⟨U,run.measured,(recipe_value_iff book).mpr ⟨L,run.events,run.union⟩⟩)
  refine ⟨t,space,mt,raw,?_⟩
  intro p mp
  obtain ⟨L,el,un⟩ := (recipe_value_iff book).mp (raw p mp)
  obtain ⟨M,W,run⟩ := interpret_open_recipe rc book ((space _).mp mp)
  have same := (recipe_result_unique el un run.events run.union).2
  rw [same]
  exact ⟨M,run⟩

theorem recipe_evaluator_unique {u : V.obj} (a : RecipeEvaluator V S c K H R t)
    (b : RecipeEvaluator V S c K H R u) : t = u := by
  apply V.map_ext a.graph b.graph
  intro p mp
  obtain ⟨_,r⟩ := a.run p mp
  obtain ⟨_,s⟩ := b.run p mp
  exact (recipe_result_unique r.events r.union s.events s.union).2

end
end IU11122
