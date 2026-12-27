import IU4101LimitPrefixCylinder
import IU4101RenderedObservation
import IU4101MixedLookup

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101RawPayload IU4101LimitLocation
open IU4101MixedLookup IU4101OrderedNumericWords
open IU4101FiniteBasis IU4101LimitPrefixCylinder IU4101RenderedObservation IU4102.Native Classical
noncomputable section
namespace IU4101PathGuardCore
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 85000000
set_option maxRecDepth 17000

/-- One internal written row is (actual limit rank index, raw path
position, internally finite vector of required numerical digits). -/
def prefixRow (P : RawPlan M) (q : N M) := limitPrefix P (lo q) (lo (hi q)) (hi (hi q))

theorem prefix_row_code (P : RawPlan M) {q : Γ → N M} (dq : Num A q) :
    Num A (fun x => prefixRow P (q x)) := limit_prefix_code P dq.lo dq.hi.lo dq.hi.hi

def guard (P : RawPlan M) (old w : N M) :=
  iter old (fun i z => append z (prefixRow P (look w i)))

theorem guard_code (P : RawPlan M) {old w n : Γ → N M}
    (du : Num A old) (dw : Num A w) (dn : Num A n) :
    Num A (fun x => guard P (old x) (w x) (n x)) :=
  Num.iter (s:=fun x i z => append z (prefixRow P (look (w x) i))) du dn
    (append_code (Num.norm (V.last A.up))
      (prefix_row_code P (dw.up.up.look (Num.norm (V.last A)).up)))

theorem row_append {P : RawPlan M} {C R : M.obj} (basis : Refined P C R) (a b : N M) (x : M.obj) :
    IU4102.row R (append a b).v x ↔ IU4102.row R a.v x ∧ IU4102.row R b.v x := by
  rw [basis.rows,basis.rows,basis.rows]
  constructor
  · rintro ⟨xP,all⟩
    have ini := append_left a b
    refine ⟨⟨xP,fun j h => ?_⟩,xP,fun j h => ?_⟩
    · exact ini.2 j h ▸ all j (tll h ini.1)
    · have bound := (append_length a b).symm ▸ plus_strict_right (lo a) h
      exact append_read_right a b h ▸ all (plus (lo a) j) bound
  · rintro ⟨⟨xP,p⟩,_,q⟩
    refine ⟨xP,fun j h => ?_⟩
    rcases append_index_cases (lo a) (lo b) j (append_length a b ▸ h) with ht|⟨k,kt,rfl⟩
    · exact ((append_left a b).2 _ ht).symm ▸ p j ht
    · exact (append_read_right a b kt).symm ▸ q k kt

theorem guard_solves {P : RawPlan M} {C R : M.obj} (basis : Refined P C R)
    (old w n : N M) (x : M.obj) :
    IU4102.row R (guard P old w n).v x ↔
      IU4102.row R old.v x ∧ ∀ i : N M, i < n → IU4102.row R (prefixRow P (look w i)).v x := by
  let F (z : N M) := IU4102.row R (guard P old w z).v x ↔
    IU4102.row R old.v x ∧ ∀ i : N M, i < z → IU4102.row R (prefixRow P (look w i)).v x
  have dc : IU823FO.D (base M) (fun v => F (asN M v)) := by
    let n := Num.norm (V.root M)
    let i := Num.norm (V.last (base M))
    let r := original_row_code (V.const R) (guard_code P (Num.const old) (Num.const w) n).v (V.const x)
    let o := original_row_code (A:=base M) (V.const R) (V.const old.v) (V.const x)
    let k := original_row_code (V.const R)
      (prefix_row_code P ((Num.const w).look i)).v (V.const x)
    exact r.iff (o.and (IU823FO.D.allN (r:=fun t i => i < asN M t →
      IU4102.row R (prefixRow P (look w i)).v x) ((i.lt n.up).imp k)))
  have step : Step (fun i z => append z (prefixRow P (look w i))) :=
    fun i z => append_code z (prefix_row_code P ((Num.const w).look i))
  apply IU823FO.D.ind (r:=F) dc _ _ n
  · unfold F guard
    rw [iter_zero _ step]
    exact ⟨fun h => ⟨h,fun i g => (lt0 i g).elim⟩,And.left⟩
  · intro i h
    unfold F at h
    unfold F guard
    rw [iter_succ _ step,row_append basis]
    change (IU4102.row R (guard P old w i).v x ∧ IU4102.row R (prefixRow P (look w i)).v x) ↔ _
    rw [h]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨a,fun j g => (ltS.mp g).elim (fun e => e.symm ▸ c) (fun k => b j k)⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨a,fun j k => b j (IU823FO.trans k (next i))⟩,b i (next i)⟩

def OpensDense (P : RawPlan M) (R U : M.obj) :=
  IU4102.graph U (IU4102.el M.omega) (fun A => M.sub A P.X) ∧
    ∀ i : N M,
      (∀ x, IU4102.row U i.v x → ∃ b : N M, IU4102.row R b.v x ∧
        ∀ y, IU4102.row R b.v y → IU4102.row U i.v y) ∧
      (∀ b : N M, (∃ x, IU4102.row R b.v x) → ∃ x, IU4102.row R b.v x ∧ IU4102.row U i.v x)

theorem actual_core_bank {P : RawPlan M} {R D : M.obj} (c : IU4101.Core M.omega P.X R D) :
    ∃ U, OpensDense P R U ∧ ∀ x, M.mem x D ↔ M.mem x P.X ∧ ∀ i : N M, IU4102.row U i.v x := by
  obtain ⟨_,U,g,p,eq⟩ := c
  refine ⟨U,⟨g,fun i => ?_⟩,fun x => (eq x).trans ?_⟩
  · obtain ⟨op,de⟩ := p i.v i.ok
    refine ⟨fun x h => ?_,fun j e => de j.v j.ok e⟩
    obtain ⟨b,bw,bx,s⟩ := op x h
    exact ⟨⟨b,bw⟩,bx,s⟩
  · exact and_congr_right fun _ => ⟨fun h i => h _ i.ok,fun h i hi => h ⟨i,hi⟩⟩

/-- Any nonempty original finite cylinder with a roster of actual
path prefixes can be refined inside the next true dense open row,
and the new original basis row still forces every frozen digit. -/
theorem refine_core_preserving_paths {P : RawPlan M} {C R U : M.obj}
    (basis : Refined P C R) (bank : OpensDense P R U) (old w i : N M)
    (ranks : ∀ j : N M, j < lo w → active P (lo (look w j)) ∧ IU4102.lim (rank P.I (lo (look w j))))
    (nonempty : ∃ x, IU4102.row R (guard P old w (lo w)).v x) :
    ∃ b : N M, ∃ y, IU4102.row R b.v y ∧
      ∀ x, IU4102.row R b.v x → IU4102.row U i.v x ∧ IU4102.row R old.v x ∧
        ∀ j k : N M, j < lo w → k < lo (hi (hi (look w j))) →
          read M (rawPath (rank P.I (lo (look w j))) x (lo (hi (look w j)))) k.v =
            (look (hi (hi (look w j))) k).v := by
  let g := guard P old w (lo w)
  obtain ⟨y,yg,yU⟩ := (bank.2 i).2 g nonempty
  obtain ⟨v,vy,force⟩ := (bank.2 i).1 y yU
  refine ⟨joinWord g v,y,(basis.join g v y).mpr ⟨yg,vy⟩,fun x hx => ?_⟩
  obtain ⟨xg,xv⟩ := (basis.join g v x).mp hx
  have h := (guard_solves basis old w (lo w) x).mp xg
  refine ⟨force x xv,h.1,fun j k jw kj => ?_⟩
  obtain ⟨a,l⟩ := ranks j jw
  exact ((limit_prefix_cylinder basis a l _ _ x).mp (h.2 j jw)).2 k kj

end IU4101PathGuardCore
