import RelativeTransfer824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- The extension of bounded truth, with no entries outside its domain. -/
def stageRelation (M : Sets.{u}) (p X T : M.obj) :=
  ∀ t, M.mem t T ↔ ∃ c s, t = M.ordered c s ∧ expression M c ∧ env M X s ∧ trueAt M X p c s

variable {X p C T U c s : M.obj}
include h
theorem relation_exists (p X : M.obj) :
    ∃ T, stageRelation M p X T ∧ ∀ U, stageRelation M p X U → U = T := by
  obtain ⟨C,d⟩ := catalog_exists h
  let q := someQ (someQ (both (ord 2 1 0)
    (both (F.exprF 3 1) (both (F.envF 3 5 0) (F.truthF 3 4 5 6 1 0)))))
  let v := push M.omega (push M.empty (push X fun _ => p))
  obtain ⟨T,f⟩ := h.separation q v
    (prodBound M (M.sUnion (M.sUnion C)) (M.power (prodBound M M.omega X)))
  have e : stageRelation M p X T := by
    intro t
    rw [f]
    have a := fun c s => F.expr_ok h (push s (push c (push t v))) 3 1 rfl
    have b := fun c s => F.env_ok h (push s (push c (push t v))) 3 5 0 rfl
    have u := fun c s => F.truth_ok h (push s (push c (push t v))) 3 4 5 6 1 0 rfl rfl
    simp only [q,some_ok,both_ok,ord_ok _ h,a,b,u,push,v]
    refine ⟨And.right,fun z => ⟨?_,z⟩⟩
    obtain ⟨c,s,rfl,⟨B,g,i,_,m⟩,es,_⟩ := z
    exact bounded_pair h (h.bound (captured h d g i c m)) (env_bound h es)
  exact ⟨T,e,fun U t => h.ext _ _ fun x => (t x).trans (e x).symm⟩

theorem relation_iff (d : stageRelation M p X T) (g : expression M c) (v : env M X s) :
    M.atPair T c s ↔ trueAt M X p c s := by
  refine ⟨?_,fun t => (d _).mpr ⟨c,s,rfl,g,v,t⟩⟩
  intro t
  obtain ⟨a,b,e,_,_,z⟩ := (d _).mp t
  obtain ⟨rfl,rfl⟩ := h.ordered_inj e
  exact z

theorem relation_table (d : stageRelation M p X T) (g : syntaxTree M C) :
    table M X p C M.omega T := by
  obtain ⟨V,v⟩ := truth_exists h g X p
  have same : ∀ i, below M C M.omega i → ∀ t, env M X t → (M.atPair T i t ↔ M.atPair V i t) :=
    fun _ u _ m => (relation_iff h d ⟨_,g,u⟩ m).trans (truth_iff h g u v m)
  rintro c u s e
  obtain ⟨i,ni,k⟩ := u
  obtain ⟨_,l,a,b,rfl,z⟩ := g _ _ k
  rw [same _ ⟨_,ni,k⟩ _ e,v _ ⟨_,ni,k⟩ _ e,node_test h,node_test h]
  exact (locality h z e fun _ ⟨j,m,u⟩ => same _ ⟨j,h.lt_nat ni m,u⟩).symm

theorem relation_standard (d : stageRelation M p X T) (f : Formula) (es : env M X s)
    {v : Nat → M.obj} (a : fits M s v (width f)) :
    M.atPair T (term M f) s ↔ interp M (fun x => M.mem x X) v f :=
  (relation_iff h d (term_ok h f) es).trans (standard h p f es a)
end Brief824.Relative
