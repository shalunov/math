import IU4101RawPayload
import IU4101InternalLabeledTruth
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Sync
open IU16410 IU823FO IU4101ChartLift IU4101CodedForce IU4101ADRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance (M : Model.{u}) : Membership M.obj M.obj := membership M
noncomputable section
set_option maxHeartbeats 1500000

abbrev Test (M : Model.{u}) := N M → M.obj → Prop

structure Schedule (P G : M.obj) (R : Test M) : Prop where
  code : ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {p : Γ → M.obj},
    Num A i → V A p → D A (fun t => R (i t) (p t))
  dense : ∀ (i : N M) p, M.mem p P → ∃ q, M.mem q P ∧ Below G q p ∧ R i q

def Hits (F : M.obj) (R : Test M) : Prop :=
  ∀ i : N M, ∃ p, M.mem p F ∧ R i p

def combine (R S : Test M) : Test M := fun n p =>
  (lo n = 0 ∧ R (hi n) p) ∨ (lo n ≠ 0 ∧ S (hi n) p)

variable {P G F : M.obj} {R S : Test M}

theorem Schedule.combine (r : Schedule P G R) (s : Schedule P G S) :
    Schedule P G (IU4101Sync.combine R S) := by
  constructor
  · intro Γ A i p n v
    have c := n.lo.eq (Num.const 0)
    exact (c.and (r.code n.hi v)).or (c.neg.and (s.code n.hi v))
  · intro i p hp
    by_cases h : lo i = 0
    · obtain ⟨q,qP,qp,z⟩ := r.dense (hi i) p hp
      exact ⟨q,qP,qp,.inl ⟨h,z⟩⟩
    · obtain ⟨q,qP,qp,z⟩ := s.dense (hi i) p hp
      exact ⟨q,qP,qp,.inr ⟨h,z⟩⟩

theorem split_hits (hit : Hits F (combine R S)) : Hits F R ∧ Hits F S := by
  constructor
  · intro i
    obtain ⟨p,pf,h⟩ := hit (cp 0 i)
    exact ⟨p,pf,by simpa [combine,lo_cp,hi_cp] using h⟩
  · intro i
    obtain ⟨p,pf,h⟩ := hit (cp (IU823FO.S 0) i)
    exact ⟨p,pf,by simpa [combine,lo_cp,hi_cp,sn] using h⟩

theorem table (r : Schedule P G R) :
    ∃ D, IU4102.fam D (IU4102.el M.omega) ∧ ∀ i d, IU4102.val D i d →
      Dense P G d ∧ ∀ q, M.mem q d → R (asN M i) q := by
  let cell (i : M.obj) := pick M.empty fun d =>
    ∀ q, M.mem q d ↔ M.mem q P ∧ R (asN M i) q
  have cellSpec (i q : M.obj) : M.mem q (cell i) ↔ M.mem q P ∧ R (asN M i) q := by
    obtain ⟨d,rd⟩ := sep P (r.code (Num.const (asN M i)) (V.root M))
    have eq : cell i = d := pick_spec rd (fun d' rd' =>
      M.ext _ _ fun p => (rd' p).trans (rd p).symm)
    exact eq.symm ▸ rd q
  have c : V (base M) cell := by
    apply V.pick (r := fun i d => ∀ q, M.mem q d ↔ M.mem q P ∧ R (asN M i) q)
      (V.const M.empty)
    apply D.all
    let q := V.last (base M).up
    exact (q.mem (V.last (base M)).up).iff ((q.mem (V.const P)).and
      (r.code (Num.norm (V.root M)).up.up q))
  obtain ⟨D,df,rd⟩ := graph_exact M.omega (P := fun _ => True) c (fun _ _ => trivial)
  refine ⟨D,df,fun i d id' => ?_⟩
  obtain ⟨_,rfl⟩ := (rd i d).mp id'
  refine ⟨fun p hp => ?_,fun q qd => ((cellSpec i q).mp qd).2⟩
  obtain ⟨q,qp,le,rq⟩ := r.dense (asN M i) p hp
  exact ⟨q,qp,le,(cellSpec i q).mpr ⟨qp,rq⟩⟩

theorem code_val {f x y : Γ → M.obj} (df : V A f) (dx : V A x) (dy : V A y) :
    D A (fun t => IU4102.val (f t) (x t) (y t)) :=
  ((dx.ord dy).mem df).congr (fun _ => (val_iff _ _ _).symm)

def Decision (E T X : M.obj) : Test M := fun n p =>
  IU4102.val X n.v p ∨ Trigger E T X n.v p

theorem decisions (H : IU4102.ZF M.obj) {E T X : M.obj} (fr : Frame P G)
    (ev : ∀ n : M.obj, M.mem n M.omega → ∀ p, IU4102.val X n p ↔ NorTruth P G E T X n p) :
    Schedule P G (Decision E T X) := by
  constructor
  · intro Γ A i p n v
    refine (code_val (V.const X) n.v v).or ((code_val (V.const T) n.v v).or ?_)
    apply D.ex
    exact (code_val (V.const E) n.v.up (V.last A)).and
      (code_val (V.const X) (V.last A) v.up)
  · intro i p hp
    obtain ⟨d,dn,rd⟩ := node_decision_dense H fr ev i.ok
    obtain ⟨q,qP,qp,qd⟩ := dn p hp
    exact ⟨q,qP,qp,((rd q).mp qd).2⟩

end
end IU4101Sync
