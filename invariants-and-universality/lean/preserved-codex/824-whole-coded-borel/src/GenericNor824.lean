import CoinForcing824
import NodeChildren824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
open Syntax UnionCode Run
open IU11121.Forcing (Generic Refines)
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : choice V.toSets)
variable {G : Set V.obj} (g : Generic (coinOrder (V:=V) h z) G)
variable {p q f A i b k : V.obj}

include g
theorem generic_above (v : p ∈ G) (cq : code V.toSets q)
    (l : aeLe V.toSets (event V.toSets p) (event V.toSets q)) : q ∈ G := by
  have a : condition V.toSets p := g.valid _ v
  refine g.weaker p v q ⟨a,⟨cq,fun n => a.2 (null_sub (null_union h z l n) ?_)⟩,l⟩
  intro r _ e
  exact (Classical.em (event V.toSets q r)).elim Or.inr (fun m => .inl ⟨e,m⟩)

theorem generic_equiv (cp : code V.toSets p) (cq : code V.toSets q)
    (e : ∀ r, real V.toSets r → (event V.toSets p r ↔ event V.toSets q r)) :
    p ∈ G ↔ q ∈ G :=
  ⟨fun a => generic_above h z g a cq (ae_of h fun _ r => (e _ r).mp),
   fun a => generic_above h z g a cp (ae_of h fun _ r => (e _ r).mpr)⟩

theorem generic_pair (u : p ∈ G) (v : q ∈ G) :
    positive V.toSets (fun r => event V.toSets p r ∧ event V.toSets q r) := by
  obtain ⟨s,rs,a,d⟩ := g.directed p u q v
  have m : condition V.toSets s := g.valid _ rs
  intro n
  refine m.2 (null_sub (null_union h z n (null_union h z a.2.2 d.2.2)) ?_)
  intro x _ y
  by_cases l : event V.toSets p x
  · by_cases b : event V.toSets q x
    · exact .inl ⟨l,b⟩
    · exact .inr (.inr ⟨y,b⟩)
  · exact .inr (.inl ⟨y,l⟩)

omit g in
theorem child_regions {M : Sets.{0}} (m : ZF M) {r T : M.obj}
    (c : code M r) (a : events M T) (x : M.obj) :
    ∃ D, ∀ p, M.mem p D ↔ code M p ∧
      ∃ j, nat M j ∧ edge M r x j ∧ aeLe M (event M p) (event M (M.app T j)) := by
  obtain ⟨C,o⟩ := code_domain m
  obtain ⟨L,t⟩ := internal_order m
  obtain ⟨_,b⟩ := a.1
  let s := push M.omega (push M.one (push r (push x (push T fun _ => L))))
  let w := someQ (both (.mem 0 2) (both (arc 2 3 4 5 0) (someQ (both (cell 7 1 0) (cell 8 2 0)))))
  obtain ⟨D,u⟩ := m.separation w s C
  refine ⟨D,fun p => ?_⟩
  rw [u,o]
  apply and_congr_right
  intro cp
  unfold w
  rw [some_ok]
  apply exists_congr
  intro j
  have y := arc_ok m (push j (push p s)) 2 3 4 5 0 rfl rfl c.1
  rw [both_ok,mem_ok,both_ok,y,some_ok]
  apply and_congr_right
  intro nj
  have nj' : nat M j := nj
  simp only [both_ok,cell_ok _ m,push,s,m.cell_app b nj',exists_eq_left',t p,cp,a.2 j nj',true_and]

theorem generic_nor (wo : ∀ D, ∃ E, wellOrder V.toSets D E)
    (cp : code V.toSets p) (e : nodeEvents V.toSets p f f A)
    (v : idx V.toSets b k i) (s : ¬V.mem b V.two) :
    V.app A i ∈ G ↔ ∀ j, edge V.toSets p i j → V.app A j ∉ G := by
  have ci := e.1.2 i v.2.2.1
  constructor
  · intro m j u n
    have nj : nat V.toSets j := by obtain ⟨_,d,_⟩ := u; exact d.2.1
    exact generic_pair h z g m n ((boolean_nor h z wo cp e v s ci).mp
      (ae_of h fun _ _ => id) j nj u)
  intro m
  obtain ⟨D,a⟩ := child_regions h cp e.1 i
  obtain ⟨r,l,y|y⟩ := g.ground D
  · obtain ⟨_,j,nj,t,w⟩ := (a r).mp y
    exact (m j t (generic_above h z g l (e.1.2 _ nj) w)).elim
  have cr : condition V.toSets r := g.valid _ l
  apply generic_above h z g l ci
  apply (boolean_nor h z wo cp e v s cr.1).mpr
  intro j nj t
  apply Classical.byContradiction
  intro o
  obtain ⟨d,u,r'⟩ := refines h cr.1 (e.1.2 _ nj) o
  exact y d ⟨u.1,cr,u.2⟩ ((a _).mpr ⟨u.1.1,j,nj,t,r'.2⟩)

end Brief824.Degree
