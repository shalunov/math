import IU891Roster
import IU881Avoidance

/-! Simultaneous least suppliers on the same graph F. The public
single-program avoidance theorem rules out the retained escape case. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

variable {F : M.obj}

theorem no_escape (ad : AD M) (b : Real M) : ¬ Escape b := by
  rintro ⟨c,g,h⟩
  exact no_new_constant ad ⟨c,b,g,h⟩

theorem supplied_block (ad : AD M) (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (l : k < W.n) (h : M.mem k.v W.tags) :
    OrderConstraint M W.full (priorAndBlock W.w W.n k) (tuples W.w k)
      (W.rows k) F (projections T) (sites T) T.outcomes T.full ∧
    Correct M W.full (priorAndBlock W.w W.n k) (W.rows k) (read M W.params k.v)
      F (sites T) (parameters T) (projections T) := by
  obtain ⟨u,e⟩ := same_outcome_constraints ad r
    (source_projection W.valid l (W.random k l h)) (full_outputs ad T)
  exact ⟨u,e.resolve_right fun ⟨_,_,z⟩ => no_escape ad _ z⟩

def participants (W T : Word M) (F : M.obj) (k : N M) :=
  active M W.full (priorAndBlock W.w W.n k) (W.rows k) F (projections T) (sites T)

def supplier (W T : Word M) (F : M.obj) (k : N M) (x : M.obj) :=
  IU891.chosen M W.full (priorAndBlock W.w W.n k) (W.rows k) F (projections T) x

theorem priorV (W : Word M) {a : Γ → N M} (d : Num A a) :
    V A (fun z => priorAndBlock W.w W.n (a z)) :=
  vgraph (V.const _) ((truncV d.up (V.last _)).ord ((V.last _).rd d.up.v))

theorem useAtD (W T : Word M) (F : M.obj) {a b : Γ → N M} {x : Γ → M.obj}
    (d : Num A a) (e : V A x) (g : Num A b) :
    D A (fun z => Uses M W.full (priorAndBlock W.w W.n (a z))
      (W.rows (a z)) F (projections T) (x z) (b z)) := by
  apply D.and (g.v.mem ((V.const W.indices).rd d.v))
  apply IU882.dBig
  exact belowD ((secondV ((priorV W d.up).rd (V.last _))).rd g.up.v)
    (((V.const _).rd e.up).rd ((V.const F).rd (V.last _)))

theorem supplierV (W T : Word M) (F : M.obj) {a : Γ → N M} {x : Γ → M.obj}
    (d : Num A a) (e : V A x) : Num A (fun z => supplier W T F (a z) (x z)) := by
  apply Num.pick
  have b := Num.norm (V.last A)
  apply D.and (useAtD W T F d.up e.up b)
  apply D.allN
  have i := Num.norm (V.last A.up)
  exact (i.lt b.up).imp (useAtD W T F d.up.up e.up.up i).neg

theorem participant_iff (F : M.obj)
    (l : k < W.n) (h : M.mem k.v W.tags) (u : T.site j t) :
    M.mem (M.ordered j.v t) (participants W T F k) ↔
      ∃ s, M.mem s (W.rows k) ∧ Supplies M W.full (priorAndBlock W.w W.n k) s F
        (position T.w T.n j t) := by
  have z := source_projection W.valid l (W.random k l h)
  rw [participants,Word.full,Word.rows,active_exact z,and_iff_right (site_in u),projections_read u]
  done

theorem supplier_property (ad : AD M) (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (l : k < W.n) (h : M.mem k.v W.tags) (u : T.site j t)
    (g : M.mem (M.ordered j.v t) (participants W T F k)) :
    let b := supplier W T F k (M.ordered j.v t)
    W.site k b.v ∧ TLe (W.par k b.v) (T.par j t) ∧
    Supplies M W.full (priorAndBlock W.w W.n k) b.v F (position T.w T.n j t) := by
  have z := (supplied_block ad r l h).2
  have p := z.1.2 _ g
  have e := z.2.1 _ g
  unfold participants at g
  rw [allocation_get g] at p
  rw [allocation_get g,projections_read u,parameters_read u] at e
  exact ⟨⟨l,h,p⟩,e.2,e.1⟩

theorem suppliers_distinct (ad : AD M) (r : Realizes M W.outcomes W.full T.outcomes T.full F)
    (l : k < W.n) (h : M.mem k.v W.tags)
    (u : M.mem x (participants W T F k)) (v : M.mem y (participants W T F k))
    (e : supplier W T F k x = supplier W T F k y) : x = y := by
  apply (supplied_block ad r l h).2.2.2 x y u v
  unfold participants at u v
  rw [allocation_get u,allocation_get v]
  exact congrArg N.v e

end IU891.Ordered
