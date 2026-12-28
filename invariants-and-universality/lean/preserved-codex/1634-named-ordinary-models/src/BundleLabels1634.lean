import CohenAccept1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y V L R J C G W Z I : ZFSet.{u}}

include U in
theorem comp_map (im : I ∈ M) (vm : V ∈ M) (ym : Y ∈ M) (cm : C ∈ M) (lm : L ∈ M)
    (c : IsFunc I V C) (l : IsFunc V Y L) :
    ∃ F ∈ M, IsFunc I Y F ∧ ∀ i x y, pair i x ∈ C → pair x y ∈ L → pair i y ∈ F := by
  let F := relation I Y (fun i y => ∃ x ∈ V, pair i x ∈ C ∧ pair x y ∈ L)
  have h (i x y) (a : pair i x ∈ C) (b : pair x y ∈ L) : pair i y ∈ F :=
    rel_mem.mpr ⟨(pair_mem_prod.mp (c.1 a)).1,(pair_mem_prod.mp (l.1 b)).2,
      _,(pair_mem_prod.mp (c.1 a)).2,a,b⟩
  refine ⟨F,part_func U im ym cm lm vm,⟨fun _ q => (mem_sep.mp q).1,?_⟩,h⟩
  intro i j
  obtain ⟨x,a,_⟩ := c.2 i j
  obtain ⟨y,b,_⟩ := l.2 _ (pair_mem_prod.mp (c.1 a)).2
  refine ⟨_,h _ _ _ a b,?_⟩
  intro t m
  obtain ⟨_,_,_,_,a',b'⟩ := rel_mem.mp m
  exact func_single l (func_single c a' a ▸ b') b

include U in
theorem expanded_rows (ym : Y ∈ M) (vm : V ∈ M) (wm : omega ∈ M) (cm : C ∈ M)
    (jm : J ∈ M) (c : IsFunc Y V C) (j : IsFunc (prod V grid) V J) :
    ∃ F ∈ M, IsFunc (prod Y grid) V F ∧ ∀ x i t n, pair x i ∈ C →
      pair (pair i n) t ∈ J → pair (pair x n) t ∈ F := by
  let F := relation (prod Y grid) V (fun p t => ∃ x ∈ Y, ∃ n ∈ grid,
    p = pair x n ∧ ∃ i ∈ V, pair x i ∈ C ∧ pair (pair i n) t ∈ J)
  have g : grid ∈ M := U.prod wm wm
  have p := U.prod ym g
  have a := ((two cm jm).cons ym).cons g
  have b := (a.cons vm).cons p
  have fm : F ∈ M := relation_mem U p vm a (by space_def U b)
  have e (x i t n) (m : pair x i ∈ C) (h : pair (pair i n) t ∈ J) : pair (pair x n) t ∈ F := by
    obtain ⟨l,r⟩ := pair_mem_prod.mp (c.1 m)
    obtain ⟨z,k⟩ := pair_mem_prod.mp (j.1 h)
    have s := (pair_mem_prod.mp z).2
    exact rel_mem.mpr ⟨pair_mem_prod.mpr ⟨l,s⟩,k,x,l,n,s,rfl,i,r,m,h⟩
  refine ⟨F,fm,⟨fun _ q => (mem_sep.mp q).1,?_⟩,e⟩
  intro p h
  obtain ⟨x,q,n,w,rfl⟩ := mem_prod.mp h
  obtain ⟨i,l,_⟩ := c.2 x q
  obtain ⟨t,r,_⟩ := j.2 _ (pair_mem_prod.mpr ⟨(pair_mem_prod.mp (c.1 l)).2,w⟩)
  refine ⟨_,e _ _ _ _ l r,?_⟩
  intro z m
  obtain ⟨_,_,_,_,_,_,b,_,_,k,t'⟩ := rel_mem.mp m
  obtain ⟨rfl,rfl⟩ := pair_inj.mp b
  exact func_single j (func_single c k l ▸ t') r

include U in
theorem left_bundle (y : Pow M omega Y) (vm : V ∈ M) (wm : omega ∈ M)
    (cm : C ∈ M) (jm : J ∈ M) (lm : L ∈ M) (gm : G ∈ M) (m : W ∈ M)
    (c : IsFunc Y V C) (j : IsFunc (prod V grid) V J) (l : IsFunc V V L)
    (g : IsFunc V Y G) (w : Injects (prod grid omega) omega W) :
    ∃ F ∈ M, IsFunc Y Y F ∧ ∀ x z, pair x z ∈ F → ∀ i t n u v, pair x i ∈ C →
      pair (pair i n) t ∈ J → pair t u ∈ L → pair u v ∈ G → SliceCode W z n = v := by
  have p := U.prod y.1 (U.prod wm wm)
  obtain ⟨F,fm,f,h⟩ := expanded_rows U y.1 vm wm cm jm c j
  obtain ⟨T,tm,t,e⟩ := comp_map U p vm vm fm lm f l
  obtain ⟨K,km,k,s⟩ := comp_map U p vm y.1 tm gm t g
  obtain ⟨B,bm,b,d⟩ := bundle_map U wm y m w km k
  exact ⟨_,bm,b,fun _ _ a _ _ _ _ _ v q u r => d _ _ a _
    (pair_mem_prod.mp (pair_mem_prod.mp (j.1 q)).1).2 _
    (s _ _ _ (e _ _ _ (h _ _ _ _ v q) u) r)⟩

end IU1634.Internal
