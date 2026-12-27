import MinimalModel824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

open Indexed UnionCode Approx Game

include h
theorem exact_tower (p a : M.obj) (o : M.Ordinal a) :
    ∃ G, graph M p a G ∧ (∀ H, graph M p a H → H = G) ∧ continuous M p G ∧
      (∀ i, M.mem i a → ∃ X, M.atPair G i X ∧ ∀ Y, M.atPair G i Y → Y = X) ∧
      ∀ i X, M.atPair G i X → M.isTrans X ∧ height M i X ∧ inside M p X ∧
        (∃ T, stageRelation M p X T ∧ (∀ U, stageRelation M p X U → U = T) ∧
          (∀ C, syntaxTree M C → table M X p C M.omega T) ∧
          ∀ (f : Formula) s v, env M X s → fits M s v (width f) →
            (M.atPair T (term M f) s ↔ interp M (fun x => M.mem x X) v f)) ∧
        (∃ Y, defP M p X Y ∧ ∀ Z, defP M p X Z → Z = Y) := by
  obtain ⟨G,g,c,t,u,tr⟩ := tower h p o
  refine ⟨G,g,unique_graph h g,c,?_,?_⟩
  · intro i m
    obtain ⟨X,v⟩ := t i m
    exact ⟨X,v,fun _ a => u _ _ _ a v⟩
  intro i X v
  obtain ⟨m,l⟩ := (graph_iff h g i X).mp v
  have d := ZF.downward o m
  obtain ⟨T,r,b⟩ := relation_exists h p X
  exact ⟨tr _ _ v,heights h p i d _ l,level_inside h d l,⟨T,r,b,
    fun _ => relation_table h r,fun f _ _ e a => relation_standard h r f e a⟩,successor h p X⟩

/-- The inner structure used for the coded Borel corollary. The only
inputs are bare ZF and the actual code in the outer structure. -/
theorem real_code_inner_model {p : M.obj} (cp : code M p) :
    ∃ (N : Sets.{u}) (j : Inner N M) (a : N.obj),
      pureZFC N ∧ code N a ∧ j.i a = p ∧ (∀ t, (∃ x, j.i x = t) ↔ inside M p t) ∧
      (∀ x, inside N a x) ∧ sharesOrdinals j ∧ j.i N.omega = M.omega ∧
      (∀ i X, N.Ordinal i → (level M p (j.i i) (j.i X) ↔ level N a i X)) ∧
      presents N a (precedes N a) precedesF ∧
      (∀ A, ∃ E, wellOrder N A E ∧ ∀ x y,
        N.atPair E x y ↔ N.mem x A ∧ N.mem y A ∧ precedes N a y x) ∧
      (∀ x y, real N x → real N y → (tle M (j.i x) (j.i y) ↔ tle N x y)) ∧
      (∀ x s, real N x → real N s → (I M p (j.i x) (j.i s) ↔ I N a x s)) ∧
      ((∀ x, real M x → ideal M p x) → ∀ x, real N x → ideal N a x) ∧
      (∀ b s, real N b → real N s →
        ((∀ x, real M x → tle M (j.i b) x → I M p x (j.i s)) ↔
          ∀ x, real N x → tle N b x → I N a x s) ∧
        ((∀ x, real M x → tle M (j.i b) x → ¬I M p x (j.i s)) ↔
          ∀ x, real N x → tle N b x → ¬I N a x s)) ∧
      (cone N (fun x => I N a x x) → cone M (fun x => I M p x x)) ∧
      (∀ q d, code N q → code N d →
        ∃ W E f F, works N W ∧ works M (j.i W) ∧ turns N E ∧ turns M (j.i E) ∧
          represented N q f ∧ represented M (j.i q) F ∧
          Word.allBasic j.inside f ∧ Word.allBasic j.outside F ∧
          (∀ r, real N r → M.app F (j.i r) = j.i (N.app f r)) ∧
          (∀ side, rankedSearch j W E a d f F side ∧
            ((¬ counter j.outside (j.i W) (j.i E) p (j.i d) F side) ↔
             ¬ counter j.inside W E a d f side)) ∧
          (chooses j.outside (j.i W) (j.i E) p (j.i d) F ↔ chooses j.inside W E a d f)) := by
  obtain ⟨z,e,_,v,y,_,_,o,l,d,w,b⟩ := real_inner_zfc h cp.1
  obtain ⟨i,s,_,c⟩ := relative_ideal h cp
  let j := embedding h p
  have tr := internal_transfer j
  refine ⟨model h p,j,parameter h cp.1,z,inner_code h cp,e,y,v,o,b,l,d,w,tr.2.1,
    (tr.2.2.2.2 _ (inner_code h cp)).1,i,s,c,?_⟩
  intro q t cq ct
  obtain ⟨W,E,f,F,r,u,k,g,a,m,n,b',t',_,h',v'⟩ := relative_selector h cp cq ct
  exact ⟨W,E,f,F,r,u,k,g,a,m,n,b',t',fun side => (h' side).2.2,v'⟩
end Brief824.Relative
