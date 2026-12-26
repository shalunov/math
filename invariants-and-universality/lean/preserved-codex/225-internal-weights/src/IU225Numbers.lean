import IU225Endpoint
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

/-- An arbitrary internally countable roster, given an injection into
omega. The domain need not be a set of natural numbers. -/
structure Roster (M : Model.{u}) where
  domain : M.obj
  index : M.obj
  size : M.obj
  param : M.obj
  nat : ∀ p, M.mem p domain → M.mem (read M index p) M.omega
  inj : ∀ p q, M.mem p domain → M.mem q domain → read M index p = read M index q → p = q
  pos : ∀ p, M.mem p domain → 0 < asN M (read M size p)

namespace Roster
variable (R : Roster M)
def name (p : M.obj) := asN M (read M R.index p)
theorem name_eq {p : M.obj} (u : M.mem p R.domain) :
    (R.name p).v = read M R.index p := by
  unfold name asN; rw [dite_eq_left (R.nat _ u)]
def unname (i : N M) := pick M.empty fun p => M.mem p R.domain ∧ read M R.index p = i.v
theorem retract {p : M.obj} (u : M.mem p R.domain) : R.unname (R.name p) = p := by
  unfold unname; apply pick_spec
  · exact ⟨u,(R.name_eq u).symm⟩
  · exact fun q h => R.inj _ _ h.1 u (h.2.trans (R.name_eq u))
theorem present :
    ∃ A : ListCode M,
      (∀ i : N M, Has A.dom i ↔ ∃ p, M.mem p R.domain ∧ R.name p = i) ∧
      ∀ p, M.mem p R.domain →
        A.len (R.name p) = asN M (read M R.size p) ∧
        A.baseAt (R.name p) = view M (read M R.param p) := by
  obtain ⟨dom,m⟩ := replace (M:=M) R.domain (f:=fun p => read M R.index p) (by fd)
  have eq (i : N M) : Has dom i ↔ ∃ p, M.mem p R.domain ∧ R.name p = i := by
    rw [Has,m]
    exact ⟨fun ⟨p,h,k⟩ => ⟨p,h,N.ext ((R.name_eq h).trans k.symm)⟩,
      fun ⟨p,h,k⟩ => ⟨p,h,(congrArg N.v k).symm.trans (R.name_eq h)⟩⟩
  have table (f : M.obj) : ∃ b, ∀ i : N M, get b i = read M f (R.unname i) := by
    apply seq_exists M (f:=fun i => read M f (R.unname i))
    unfold unname
    apply V.rd (V.const _); apply V.pick (V.const _); fd
  obtain ⟨s,hs⟩ := table R.size
  obtain ⟨b,hb⟩ := table R.param
  have size (p) (hp : M.mem p R.domain) :
      val M s (R.name p) = asN M (read M R.size p) :=
    congrArg (asN M) ((hs _).trans (congrArg (read M R.size) (R.retract hp)))
  have pos (i : N M) (h : Has dom i) : 0 < val M s i := by
    obtain ⟨p,hp,rfl⟩ := (eq _).mp h
    rw [size _ hp]; exact R.pos p hp
  exact ⟨⟨dom,s,b,pos⟩,eq,fun p hp => ⟨size _ hp,
    congrArg (view M) ((hb _).trans (congrArg (read M R.param) (R.retract hp)))⟩⟩
end Roster

variable {A B : ListCode M} {w : Plan M} {d v : M.obj}

/-- The disjoint sum of the finite ordinals of assigned weights. -/
def summands (A : ListCode M) (d v : M.obj) (q : N M) :=
  collect M fun x => cp (lo x) (hi x) = x ∧ Has A.dom (lo x) ∧
    val M d (lo x) = q ∧ hi x < val M v (lo x)

def Numeric (A B : ListCode M) (d v : M.obj) :=
  (∀ p : N M, Has A.dom p →
     val M v p = 0 ∨
     (Has B.dom (val M d p) ∧ Legal A B p (val M d p) ∧
       (val M v p = 1 ∨ val M v p = A.len p))) ∧
  (∀ q : N M, Has B.dom q → Count (summands A d v q) (B.len q))

theorem tokens_eq (A : ListCode M) (w : Plan M) (v : M.obj)
    (u : ∀ p, Has w.used p → Has A.dom p)
    (h : ∀ p, Has A.dom p → w.weight A p = val M v p) (q : N M) :
    w.tokens A q = summands A w.route v q := by
  let P := fun x => cp (lo x) (hi x) = x ∧ Has A.dom (lo x) ∧
    val M w.route (lo x) = q ∧ hi x < val M v (lo x)
  have e : w.Slot A q = P := by
    funext x
    apply propext
    constructor
    · intro t
      have a := t.1.1
      have b := u _ t.2.1
      have i := (w.contribution b q (hi x)).mp (by rw [a]; exact (w.tokens_iff _ _ _).mpr t)
      exact ⟨a,b,i.1,by rw [← h _ b]; exact i.2⟩
    rintro ⟨a,b,l,r⟩
    have i := (w.contribution b q (hi x)).mpr ⟨l,by rw [h _ b]; exact r⟩
    rw [a] at i
    exact (w.tokens_iff _ _ _).mp i
  exact congrArg (collect M) e

theorem Weights.numeric (h : Weights A B w) : ∃ d v, Numeric A B d v := by
  obtain ⟨v,e⟩ := code (M:=M) (f:=w.weight A) (by
    unfold Plan.weight ListCode.len Has; fd)
  refine ⟨w.route,v,?_,?_⟩
  · intro p _
    rw [e,Plan.weight]
    by_cases a : Has w.used p
    · rw [ite_eq_left a]
      refine .inr ⟨(h.assigned p a).2.1,(h.assigned p a).2.2,?_⟩
      split
      · exact .inr rfl
      · exact .inl rfl
    exact .inl (ite_eq_right a)
  · intro q hq
    rw [← tokens_eq A w v (fun p k => (h.assigned p k).1)
      (fun p _ => (congrFun e p).symm)]
    exact h.totals q hq

theorem Numeric.plan (h : Numeric A B d v) : ∃ w, Weights A B w := by
  let P := fun p => Has A.dom p ∧ val M v p ≠ 0
  let Q := fun p => val M v p = A.len p
  let w : Plan M := ⟨collect M P,d,collect M Q⟩
  have used (p) : Has w.used p ↔ P p :=
    collect_spec (P:=P) (by unfold P Has; fd) _
  have full (p) : Has w.full p ↔ Q p :=
    collect_spec (P:=Q) (by unfold Q ListCode.len; fd) _
  have eq (p) (hp : Has A.dom p) : w.weight A p = val M v p := by
    unfold Plan.weight
    by_cases a : val M v p = 0
    · rw [ite_eq_right (fun l => ((used _).mp l).2 a),a]
    rw [ite_eq_left ((used _).mpr ⟨hp,a⟩)]
    by_cases b : Q p
    · rw [ite_eq_left ((full _).mpr b)]; exact Eq.symm b
    rw [ite_eq_right (fun l => b ((full _).mp l))]
    exact (((h.1 p hp).resolve_left a).2.2.resolve_right b).symm
  refine ⟨w,?_,?_⟩
  · intro p hp
    obtain ⟨l,u⟩ := (used _).mp hp
    have a := (h.1 p l).resolve_left u
    exact ⟨l,a.1,a.2.1⟩
  intro q hq
  rw [tokens_eq A w v (fun p k => ((used p).mp k).1) eq]
  exact h.2 q hq

theorem numeric_iff (A B : ListCode M) :
    (∃ w, Weights A B w) ↔ ∃ d v, Numeric A B d v :=
  ⟨fun ⟨_,h⟩ => h.numeric,fun ⟨_,_,h⟩ => h.plan⟩

def PrintedNumeric (M : Model.{u}) : Prop :=
  AD M → ∀ A B : ListCode M, RKImage A B ↔ ∃ d v, Numeric A B d v

theorem conditional_numeric (M : Model.{u})
    (m : AD M → ∀ B : ListCode M, Marginal B)
    (e : AD M → ∀ A B : ListCode M, PrincipalExtraction A B)
    (p : AD M → ∀ A B : ListCode M, ProductTransport A B) : PrintedNumeric M :=
  fun ad A B => (conditional225 M m e p ad A B).trans (numeric_iff A B)
end IU225
