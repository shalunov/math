import FirstJump.Minima.Internal.Chain
import FirstJump.Minima.Internal.Null
import RR.ModelDegreeGraph
import RR.ModelBoundary

/-! Private comparison of statement languages only. No first-jump reverse proof here. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal FirstJump.Minima.Internal
noncomputable section
namespace FirstJump.StatementAudit
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

def MapOnDegrees (F : Real M → M.obj) :=
  (∃ s, ∀ z, M.mem z s ↔ ∃ x : Real M, z = M.ordered x.v (F x)) ∧
  (∀ x, ∃ v : Real M, F x = degree v) ∧
  ∀ x y, degree x = degree y → F x = F y

def Cone (P : Real M → Prop) := ∃ b, ∀ y, TLe b y → P y
def Often (P : Real M → Prop) := ∀ b, ∃ y, TLe b y ∧ P y

def Contains (U : Real M) (j : N M) (r : Real M) :=
  ∃ w, M.mem (cp j w).v U.v ∧ InCyl r w

def Program (o U : Real M) :=
  ∃ h : Fn M, Computes (bit o) h ∧
    ∀ j w, M.mem (cp j w).v U.v ↔ ∃ t, h (cp j t) = cp 1 w

def CostBound (U : Real M) :=
  ∀ j n : N M, stretch (charge U j n) (S j) ≤ pow n

def ML (y r : Real M) :=
  ∀ (h : Fn M) (U : Real M), Computes (bit y) h →
    (∀ j w, M.mem (cp j w).v U.v ↔ ∃ t, h (cp j t) = cp 1 w) →
    CostBound U → ∃ j, ¬ Contains U j r

theorem test_comparison (y r : Real M) :
    ML y r ↔ ∀ e : N M,
      (∀ j n : N M, stretch (size (Oracle.Seen y e j n) n) (S j) ≤ pow n) →
      ∃ j, ¬Oracle.LevelOpen y e j r :=
  Oracle.random_iff y r

def IncreasingName (y m : Real M) :=
  ∃ a b : Fn M, Computes (bit y) a ∧ Computes (bit y) b ∧
    (∀ i, 0 < b i) ∧
    (∀ s t, s ≤ t → Rounding.times (b t) (a s) ≤ Rounding.times (b s) (a t)) ∧
    ∀ i k, (∃ s, Rounding.times (b s) k < stretch (a s) i) ↔
      (∃ t, stretch k t < stretch (Cubical.rank m t) i)

def Tests (y v m : Real M) :=
  ∃ V W, Program v V ∧ Program (jump y) W ∧ CostBound W ∧
    ∀ j : N M, Contains V j m ∧ ∃ E : M.obj, M.sub E (M.power M.omega) ∧
      (∀ r : Real M, M.mem r.v E ↔ Contains V j r ∧ ¬ Contains W j r) ∧
      ∀ k : N M, ∃ U : Real M,
        (∀ n, stretch (charge U 0 n) (S k) ≤ stretch 1 n) ∧
        ∀ r : Real M, M.mem r.v E → Contains U 0 r

theorem tests_exact (y v m : Real M) : TwoTests y v m ↔ Tests y v m :=
  twoTests_iff_fairNull

theorem tests_transfer {y v w m : Real M} (le : TLe v w)
    (h : Tests y v m) : Tests y w m := by
  obtain ⟨V,W,⟨f,c,e⟩,h⟩ := h
  exact ⟨V,W,⟨f,Computes.trans le c,e⟩,h⟩

def Lower (F : Real M → M.obj) :=
  Cone fun y => ∃ v : Real M, F y = degree v ∧ TLe y v
def Upper (F : Real M → M.obj) :=
  Cone fun y => ∃ v : Real M, F y = degree v ∧ TLe v (jump y)
def I (F : Real M → M.obj) :=
  Cone fun y => ∃ v : Real M, F y = degree v ∧ TLe (jump y) v
def II (F : Real M → M.obj) :=
  Often fun y => ∃ v : Real M, F y = degree v ∧
    ∃ r, ML y r ∧ TLe r (jump y) ∧ TLe r v
def III (F : Real M → M.obj) :=
  Often fun y => ∃ v : Real M, F y = degree v ∧
    ∃ d, TLe d (jump y) ∧ TLe d v ∧ ¬∃ z, ML (join y d) z ∧ TLe d (join y z)
def IV (F : Real M → M.obj) :=
  Often fun y => ∃ v : Real M, F y = degree v ∧
    ∃ m, ML y m ∧ IncreasingName y m ∧ Tests y v m

theorem iv_exact (F : Real M → M.obj) : Cofinal (At F CommonTest) ↔ IV F := by
  unfold Cofinal At CommonTest IV Often
  simp only [tests_exact]
  exact Iff.rfl

theorem iv_any_representative {F : Real M → M.obj} (f : MapOnDegrees F) :
    IV F ↔ Often fun y => ∃ m, ML y m ∧ IncreasingName y m ∧
      ∀ v : Real M, F y = degree v → Tests y v m := by
  constructor
  · intro p b
    obtain ⟨y,d,v,e,m,r,q,h⟩ := p b
    exact ⟨y,d,m,r,q,fun w g => tests_transfer ((degree_eq _ _).mp (e.symm.trans g)).1 h⟩
  intro p b
  obtain ⟨y,d,m,r,q,h⟩ := p b
  obtain ⟨v,e⟩ := f.2.1 y
  exact ⟨y,d,v,e,m,r,q,h v e⟩

def Front (F : Real M → M.obj) := (I F → II F) ∧ (II F → III F) ∧ (III F → IV F)

theorem forward_exact (F : Real M → M.obj) : Forward F ↔ Front F := by
  unfold Forward Front
  rw [iv_exact]
  exact Iff.rfl

def ADReading (P : ∀ {M : Model.{u}}, (Real M → M.obj) → Prop) : Prop :=
  ∀ M : Model.{u}, AD M → DC M → ∀ F : Real M → M.obj, MapOnDegrees F → P F

theorem graph_comparison (P : ∀ {M : Model.{u}}, (Real M → M.obj) → Prop) :
    ADReading @P ↔ ∀ M : Model.{u}, AD M → DC M → ∀ H : M.obj,
      (∀ y : Real M, ∃ v : Real M, ∀ z, M.atPair H (degree y) z ↔ z = degree v) →
        P (fun y => read M H (degree y)) := by
  constructor
  · exact fun h M a d H t => h M a d _ (pull_degree t)
  intro h M a d F f
  obtain ⟨H,t,rfl⟩ := (degree_graph_iff F).mp f
  exact h M a d H t

theorem forward_checked :
    ∀ M : Model.{u}, AD M → DC M → ∀ F : Real M → M.obj,
      MapOnDegrees F → Lower F → Front F :=
  fun M a d F f h => (forward_exact F).mp (ad_forward M a d F f h)

def Four (F : Real M → M.obj) := (I F ↔ II F) ∧ (I F ↔ III F) ∧ (I F ↔ IV F)
def TheoremOne : Prop := ADReading.{u} (fun F => Lower F → Four F)
def Remaining : Prop := ADReading.{u} (fun F => Lower F → IV F → I F)

/-- Compare targets. This proves neither side. -/
theorem remaining_exact : TheoremOne.{u} ↔ Remaining.{u} := by
  constructor
  · exact fun h M a d F f l => (h M a d F f l).2.2.mpr
  intro h M a d F f l
  obtain ⟨p,q,s⟩ := forward_checked M a d F f l
  have t := h M a d F f l
  exact ⟨⟨p,fun b => t (s (q b))⟩,⟨fun b => q (p b),fun b => t (s b)⟩,
    ⟨fun b => s (q (p b)),t⟩⟩

def A43 : Prop := ADReading.{u} (fun {M} F =>
  Cone (fun y => ∃ v : Real M, F y = degree v ∧ TLe y v ∧ ¬TLe v y) →
  Cone (fun y => ∃ v r : Real M, F y = degree v ∧ TLe r v ∧ ML y r) ∧
  (Cone (fun y => ∃ v : Real M, F y = degree v ∧ ∃ e : N M, ∀ i : N M,
      bit v i = 1 ↔ Halts y (cp e i)) →
    Cone (fun y => F y = degree (jump y))))

theorem a43_exact : ADTheorem.{u} ↔ A43.{u} := Iff.rfl
theorem a43_graph_exact : GraphTheorem.{u} ↔ A43.{u} := graph_iff

variable {F : Real M → M.obj}

theorem often_of_cone {P : Real M → Prop} (c : Cone P) : Often P := by
  obtain ⟨b,h⟩ := c
  exact fun a => ⟨join a b,join_l _ _,h _ (join_r _ _)⟩

/-- Only the invariant, definable jump comparison is upgraded here. -/
theorem i_iff_often (ad : AD M) (f : DegreeMap F) :
    I F ↔ Often (fun y => ∃ v : Real M, F y = degree v ∧ TLe (jump y) v) := by
  refine ⟨often_of_cone,fun p => cone_of_cofinal ad _ ?_ ?_ p⟩
  · intro Γ A x a
    apply D.exR
    let v := RV.view (V.last A)
    exact ((f.1.graph a.up).eq (V.degree v)).and (D.TLe (jumpD a.up) v)
  rintro r s e ⟨v,g,d⟩
  exact ⟨v,(f.2.2 _ _ e).symm.trans g,(jump_mono ((degree_eq r s).mp e).2).trans d⟩

def Interval (F : Real M → M.obj) :=
  Cone fun y => ∃ v : Real M, F y = degree v ∧ TLe y v ∧ TLe v (jump y)
def Identity (F : Real M → M.obj) := Cone fun y => F y = degree y
def EqualsJump (F : Real M → M.obj) := Cone fun y => F y = degree (jump y)
def Corollary : Prop :=
  ADReading.{u} (fun F => Interval F → Identity F ∨ EqualsJump F)

theorem interval_exact : Interval F ↔ Lower F ∧ Upper F := by
  constructor
  · rintro ⟨b,h⟩
    constructor
    · refine ⟨b,fun y d => ?_⟩
      obtain ⟨v,e,l,_⟩ := h y d
      exact ⟨v,e,l⟩
    refine ⟨b,fun y d => ?_⟩
    obtain ⟨v,e,_,u⟩ := h y d
    exact ⟨v,e,u⟩
  rintro ⟨l,u⟩
  obtain ⟨b,h⟩ := onCone_inter l u
  refine ⟨b,fun y d => ?_⟩
  obtain ⟨⟨v,e,c⟩,w,g,t⟩ := h y d
  exact ⟨v,e,c,((degree_eq _ _).mp (e.symm.trans g)).1.trans t⟩

theorem equality_exact (u : Upper F) : EqualsJump F ↔ I F := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,fun y d => ⟨_,h y d,TLe.refl _⟩⟩
  intro p
  obtain ⟨b,h⟩ := onCone_inter p u
  refine ⟨b,fun y d => ?_⟩
  obtain ⟨⟨v,e,c⟩,w,g,t⟩ := h y d
  exact e.trans ((degree_eq _ _).mpr ⟨((degree_eq _ _).mp (e.symm.trans g)).1.trans t,c⟩)

theorem strict_exact (ad : AD M) (f : DegreeMap F) (l : Lower F) :
    OnCone (Raises F) ↔ ¬Identity F := by
  constructor
  · intro p q
    obtain ⟨b,h⟩ := onCone_inter p q
    obtain ⟨⟨v,e,_,n⟩,g⟩ := h b (TLe.refl _)
    exact n ((degree_eq _ _).mp (e.symm.trans g)).1
  intro n
  have k : ¬Often (fun y => F y = degree y) := by
    intro h
    exact n (cone_of_cofinal ad _ (fun x => (f.1.graph x).eq (V.degree x))
      (fun r s e t => (f.2.2 r s e).symm.trans (t.trans e)) h)
  obtain ⟨b,g⟩ := Classical.not_forall.mp k
  obtain ⟨c,h⟩ := l
  refine ⟨join b c,fun y d => ?_⟩
  obtain ⟨v,e,t⟩ := h y ((join_r _ _).trans d)
  exact ⟨v,e,t,fun s => g ⟨y,(join_l _ _).trans d,
    e.trans ((degree_eq _ _).mpr ⟨s,t⟩)⟩⟩

theorem corollary_exact :
    Corollary.{u} ↔ ADReading.{u} (fun F => Interval F → OnCone (Raises F) → I F) := by
  constructor
  · intro h M a d F f p g
    obtain ⟨l,u⟩ := interval_exact.mp p
    exact (equality_exact u).mp ((h M a d F f p).resolve_left ((strict_exact a f l).mp g))
  intro h M a d F f p
  obtain ⟨l,u⟩ := interval_exact.mp p
  exact Classical.or_iff_not_imp_left.mpr fun n =>
    (equality_exact u).mpr (h M a d F f p ((strict_exact a f l).mpr n))

/-- Under the upper bound, A.4.3's first conclusion supplies the very same
random in clause (ii). The converse needs AD for the A.4.3 predicate. -/
theorem random_exact (a : AD M) (f : DegreeMap F) (u : Upper F) :
    OnCone (RandomBelow F) ↔ II F := by
  constructor
  · intro p b
    obtain ⟨y,d,⟨v,r,e,t,h⟩,w,g,z⟩ := often_of_cone (onCone_inter p u) b
    exact ⟨y,d,v,e,r,h,t.trans (((degree_eq _ _).mp (e.symm.trans g)).1.trans z),t⟩
  intro h
  apply random_cone a f
  intro b
  obtain ⟨y,d,v,e,r,p,_,t⟩ := h b
  exact ⟨y,d,v,r,e,t,p⟩

end FirstJump.StatementAudit
#print FirstJump.StatementAudit.MapOnDegrees
#print FirstJump.StatementAudit.Cone
#print FirstJump.StatementAudit.Often
#print FirstJump.StatementAudit.Contains
#print FirstJump.StatementAudit.Program
#print FirstJump.StatementAudit.CostBound
#print FirstJump.StatementAudit.ML
#print FirstJump.StatementAudit.IncreasingName
#print FirstJump.StatementAudit.Tests
#print FirstJump.StatementAudit.Lower
#print FirstJump.StatementAudit.Upper
#print FirstJump.StatementAudit.I
#print FirstJump.StatementAudit.II
#print FirstJump.StatementAudit.III
#print FirstJump.StatementAudit.IV
#print FirstJump.StatementAudit.Front
#print FirstJump.StatementAudit.ADReading
#print FirstJump.StatementAudit.TheoremOne
#print FirstJump.StatementAudit.Remaining
#print FirstJump.StatementAudit.A43
#print FirstJump.StatementAudit.Interval
#print FirstJump.StatementAudit.Corollary
#check FirstJump.StatementAudit.test_comparison
#print axioms FirstJump.StatementAudit.test_comparison
#check FirstJump.StatementAudit.tests_exact
#print axioms FirstJump.StatementAudit.tests_exact
#check FirstJump.StatementAudit.tests_transfer
#print axioms FirstJump.StatementAudit.tests_transfer
#check FirstJump.StatementAudit.iv_exact
#print axioms FirstJump.StatementAudit.iv_exact
#check FirstJump.StatementAudit.iv_any_representative
#print axioms FirstJump.StatementAudit.iv_any_representative
#check FirstJump.StatementAudit.forward_exact
#print axioms FirstJump.StatementAudit.forward_exact
#check FirstJump.StatementAudit.graph_comparison
#print axioms FirstJump.StatementAudit.graph_comparison
#check FirstJump.StatementAudit.forward_checked
#print axioms FirstJump.StatementAudit.forward_checked
#check FirstJump.StatementAudit.remaining_exact
#print axioms FirstJump.StatementAudit.remaining_exact
#check FirstJump.StatementAudit.a43_exact
#print axioms FirstJump.StatementAudit.a43_exact
#check FirstJump.StatementAudit.a43_graph_exact
#print axioms FirstJump.StatementAudit.a43_graph_exact
#check FirstJump.StatementAudit.often_of_cone
#print axioms FirstJump.StatementAudit.often_of_cone
#check FirstJump.StatementAudit.i_iff_often
#print axioms FirstJump.StatementAudit.i_iff_often
#check FirstJump.StatementAudit.interval_exact
#print axioms FirstJump.StatementAudit.interval_exact
#check FirstJump.StatementAudit.equality_exact
#print axioms FirstJump.StatementAudit.equality_exact
#check FirstJump.StatementAudit.strict_exact
#print axioms FirstJump.StatementAudit.strict_exact
#check FirstJump.StatementAudit.corollary_exact
#print axioms FirstJump.StatementAudit.corollary_exact
#check FirstJump.StatementAudit.random_exact
#print axioms FirstJump.StatementAudit.random_exact
