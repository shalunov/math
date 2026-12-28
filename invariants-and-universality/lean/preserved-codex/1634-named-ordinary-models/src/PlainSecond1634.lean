import TotalDecisions1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t I H σ D : ZFSet.{u}} {P : Plain M a b c}

def Witnesses (M H D y i : ZFSet.{u}) := ∃ q ∈ M, q ∈ D ∧ Reports M H q i y

include B in
theorem thin_values (v : Levels M l a b c t) (h : Reading P.full b I σ H)
    (p : P.full.Conditions) (sep : Separates P.full H p)
    (dm : D ∈ M) (s : D ⊆ P.full.carrier) (norm : ∀ x ∈ D, Normal M x)
    (lin : ComparableTops M b D) (l : ∀ x : P.full.Conditions, x.val ∈ D → P.full.le x p)
    {y} (ym : y ∈ M) :
    AtMost M a (ZFSet.sep (Witnesses M H D y) b) := by
  have hm := h.mem
  let W := ZFSet.sep (Witnesses M H D y) b
  have wm : W ∈ M := B.sep v.second.1 (by unfold Witnesses Reports; internal_def)
  let L := relation W D (fun i q => Reports M H q i y)
  have lm : L ∈ M := B.rel wm dm (by unfold Reports; internal_def)
  have k := v.steps B
  have z := plain_size B v P
  have r := Ranked.subset B ((k.2.2.square B).rank z.1 z.2) dm s
  obtain ⟨F,fm,f,t⟩ := Ranked.pick B r wm lm (by
    intro i u
    obtain ⟨_,q,_,e,m⟩ := mem_sep.mp u
    exact ⟨q,e,rel_mem.mpr ⟨u,e,m⟩⟩)
  let Z := ZFSet.sep (fun q => ∃ i ∈ M, pair i q ∈ F) D
  have zm : Z ∈ M := B.sep dm (by internal_def)
  have u : Z ⊆ D := fun _ a => (mem_sep.mp a).1
  have hit {q i} (x : P.full.Conditions) (e : q = x.val) (j : pair i q ∈ F) :
      Positive P.full H x i y := by
    obtain ⟨_,_,_,_,rfl,m⟩ := rel_mem.mp (t j)
    subst q
    exact m
  have anti : AntichainIn P.full Z := by
    refine ⟨fun _ a => s (u a),?_⟩
    intro q r i j x d e
    obtain ⟨_,w,_,a⟩ := mem_sep.mp i
    obtain ⟨_,w',_,a'⟩ := mem_sep.mp j
    have eq := sep x (P.full.trans (p := x) (q := q) (r := p) d (l q (u i))) w w' y
      (h.down B (p := q) (q := x) d (hit q rfl a)) (h.down B (p := r) (q := x) e (hit r rfl a'))
    subst w'
    exact Subtype.ext (func_single f a a')
  have b := thin_bound B v zm anti (fun _ i => norm _ (u i)) (fun _ i _ j => lin _ (u i) _ (u j))
  refine ⟨wm,B.compose wm v.first.1 ⟨F,fm,⟨?_,f.2⟩,?_⟩ b⟩
  · intro x a
    obtain ⟨i,g,q,m,rfl⟩ := mem_prod.mp (f.1 a)
    exact pair_mem_prod.mpr ⟨g,mem_sep.mpr ⟨m,i,B.transitive wm g,a⟩⟩
  intro i j q a b
  have m := (pair_mem_prod.mp (f.1 a)).2
  exact sep ⟨q,s m⟩ (l _ m) i j y (hit _ rfl a) (hit _ rfl b)

include B in
theorem plain_second (v : Levels M l a b c t) (P : Plain M a b c)
    {G : Set P.full.Conditions} (g : Generic P.full G) : NoCollapse P.full G b := by
  intro I i σ m n f
  have im := B.transitive v.second.1 i
  obtain ⟨H,t⟩ := matrix_exists B P.full v.second.1 im m
  have h : Reading P.full b I σ H := ⟨t,m,n,v.second.1,im⟩
  obtain ⟨p,r,e⟩ := h.separate B g f.2
  obtain ⟨q,w,d⟩ := h.total B g f.1
  obtain ⟨z,_,u,l⟩ := g.directed r w
  have k : DecidesAll P.full b H z := fun x a =>
    d x (P.full.trans (p := x) (q := z) (r := q) a l)
  obtain ⟨D,dm,s,norm,lin,base,all⟩ := top_decisions B v h z k
  have hm := h.mem
  let L := relation I b (Witnesses M H D)
  have lm : L ∈ M := B.rel im v.second.1 (by unfold Witnesses Reports; internal_def)
  have v' := (v.steps B).2.1
  have a' := v'.base
  have rk := Ranked.mul B (v.bc B).1 (a'.rank a'.mem (B.idBound a'.mem))
  apply v'.next.2.1.2 _ v'.next.1
  refine a'.union B v.second.1 im lm rk (B.short v'.next v.first.1 v.second.1 i) ?_
    v.second.1 (fun _ u => u) ?_
  · intro y j
    have a := thin_values B v h p e dm s norm lin
      (fun x t => P.full.trans (p := x) (q := z) (r := p) (base x t) u) (B.transitive im j)
    exact ⟨_,a.1,fun _ w => (mem_sep.mp w).1,a.2,
      fun _ b e => mem_sep.mpr ⟨b,(rel_mem.mp e).2.2⟩⟩
  intro x a
  obtain ⟨r,t,y,j,o⟩ := all x a
  exact ⟨y,j,rel_mem.mpr ⟨j,a,_,B.transitive dm t,t,_,
    B.space.pairing (B.transitive v.second.1 a) (B.transitive im j),rfl,o⟩⟩

end IU1634.Internal
