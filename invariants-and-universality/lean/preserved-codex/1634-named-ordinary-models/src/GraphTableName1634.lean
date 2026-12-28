import GraphFormula1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {b S C L R H : ZFSet.{u}}

def TableFromGraph (N b S C L R H : ZFSet.{u}) :=
  relation (prod b b) b (TableEntry N b omega S C L R H ∅)

set_option maxHeartbeats 3600000 in
theorem graph_formula_code {N : ZFSet.{u}} (U : Space M) (V : Space N)
    {w v : Nat → ZFSet.{u}} (m : Params M w) (n : Params N v) :
    (graph_formula U m).code = (graph_formula V n).code := rfl

include B in
theorem graph_table_name (bm : b ∈ M) (sm : S ∈ M) (cm : C ∈ M) (lm : L ∈ M)
    (rm : R ∈ M) (hm : H ∈ M) (hn : HereditaryName P H) :
    ∃ τ ∈ M, HereditaryName P τ ∧ ∀ G, Generic P G →
      val P G τ = TableFromGraph (extension P G) b S C L R (val P G H) := by
  have base := B.axioms.basic.checkFragment P
  have old {x} (m : x ∈ M) := checkName_mem P base m
  have z := B.transitive B.nat omega_zero
  have zz := old z
  have c := hereditary_checkName P
  have q : Names P (fun _ => checkName P ∅) := fun _ => ⟨zz,c _⟩
  have a := (((q.more hm hn).more (old rm) (c _)).more (old lm) (c _)).more (old cm) (c _)
  have d := ((a.more (old sm) (c _)).more (old B.nat) (c _)).more (old bm) (c _)
  have p := B.space.prod bm bm
  have m := B.space.prod p bm
  obtain ⟨Y,y⟩ := pool P B.axioms (old m)
  have g := ((((((two hm z).cons rm).cons lm).cons cm).cons sm).cons B.nat).cons bm
  obtain ⟨τ,tm,_,tn,w⟩ := separate_name B.axioms y (c _) d (graph_formula B.space g).code
  refine ⟨τ,tm,tn,?_⟩
  intro G h
  have u := generic_space B.axioms h
  have inc := stock_in_extension P h B.axioms.basic
  have v := ((((((two ((mem_extension P G _).mpr ⟨H,hm,hn,rfl⟩) (inc z)).cons
    (inc rm)).cons (inc lm)).cons (inc cm)).cons (inc sm)).cons (inc B.nat)).cons (inc bm)
  apply ZFSet.ext
  intro x
  rw [w h,val_checkName P G h.nonempty,graph_formula_code B.space u g v]
  have eq : (fun i => val P G (push (checkName P b) (push (checkName P omega)
    (push (checkName P S) (push (checkName P C) (push (checkName P L) (push (checkName P R)
      (push H (fun _ => checkName P ∅))))))) i)) =
    push b (push omega (push S (push C (push L (push R (push (val P G H) (fun _ => ∅))))))) := by
      funext i
      rcases i with _|_|_|_|_|_|_|i <;> simp [push,val_checkName P G h.nonempty]
  rw [eq]
  by_cases k : x ∈ prod (prod b b) b
  · have xx := inc (B.transitive m k)
    have e := (graph_formula u v).sound x xx
    change Holds _ (push x _) _ ↔ _ at e
    rw [e]
    obtain ⟨p,l,j,i,rfl⟩ := mem_prod.mp k
    rw [TableFromGraph,rel_mem]
    constructor
    · rintro ⟨_,_,_,_,_,y,m⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp y
      exact ⟨l,i,m⟩
    exact fun z => ⟨k,_,inc (B.transitive (B.space.prod bm bm) l),_,i,rfl,z.2.2⟩
  unfold TableFromGraph relation
  exact iff_of_false (fun t => k t.1) (fun t => k (mem_sep.mp t).1)

end IU1634.Internal
