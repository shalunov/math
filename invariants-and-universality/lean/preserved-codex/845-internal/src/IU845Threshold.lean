import IU845Monotone
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {b : Base M}
open Localization
noncomputable section
variable {A x y z p i : M}

def Threshold (z i p : M) :=
  ∃ a d e, Succ z a ∧ Succ i d ∧ Succ d e ∧ OP a e p
def denom (n : N b) : Den b :=
  ⟨n.suc.suc,lt_of_le_of_lt (N.nn _) (N.ls _)⟩
def threshold (n : N b) : Fr b := mk 1 (denom n)
theorem thresholdPos (n : N b) : 0 < threshold n := Fr.mp.mpr zero_lt_one
theorem thresholdOne (n : N b) : threshold n < 1 := by
  apply (Fr.toOne _ _).mpr
  change (1 : N b) < n.suc.suc
  exact (N.lt_s _ _).mpr (N.sl (lt_of_le_of_lt (N.nn n) (N.ls n)))

theorem thresholdAnti {n k : N b} (h : n ≤ k) : threshold k ≤ threshold n := by
  apply Fr.le.mpr
  rw [one_mul,one_mul]
  change n.suc.suc ≤ k.suc.suc
  simp only [← N.sone]
  exact add_le_add_left (add_le_add_left h _) _

theorem thresholdSmall {v : Fr b} (h : 0 < v) :
    ∃ n : N b, threshold n < v := by
  obtain ⟨d,g⟩ := Fr.step h
  refine ⟨d.val,lt_of_le_of_lt (Fr.le.mpr ?_) g⟩
  rw [one_mul,one_mul]
  exact le_trans (N.ls d.val).le (N.ls d.val.suc).le

theorem thresholdEx (n : N b) (hz : EmptySet z) : ∃ p, Threshold z n.val p := by
  obtain ⟨p,op⟩ := b.Z.hasOP (1:N b).val n.suc.suc.val
  have e := b.Z.emptyEq (N.zero (b := b)) hz
  exact ⟨p,_,_,_,show Succ z (1:N b).val from e ▸ (N.succ (0:N b)),n.succ,n.suc.succ,op⟩

theorem Threshold.code (n : N b) (hz : EmptySet z) (h : Threshold z n.val p) :
    Code p (threshold n) := by
  obtain ⟨a,d,e,s,t,u,op⟩ := h
  rw [b.Z.emptyEq hz (N.zero (b := b))] at s
  rw [b.Z.succEq s (N.succ 0),b.Z.succEq u
    (show Succ d n.suc.suc.val from (b.Z.succEq n.succ t) ▸ n.suc.succ)] at op
  exact ⟨1,denom n,op,rfl⟩

theorem Threshold.unique (n : N b)
    (h : Threshold z n.val x) (e : Threshold z n.val y) : x = y := by
  obtain ⟨a,d,u,s,t,r,op⟩ := h
  obtain ⟨a',d',u',s',t',r',op'⟩ := e
  rw [b.Z.succEq t' t] at r'
  rw [b.Z.succEq s' s,b.Z.succEq r' r] at op'
  exact b.Z.uniqueOP op op'

/-- Internal rectangle cover with arbitrarily small budgets. Each
window is an increasing union of countable Borel partitions. -/
def Cover (w C z μ ρ K F : M) :=
  Graph F (fun n => n ∈ₘ w) (fun g => ∃ T, UnitCut w T ∧ Window w C z μ ρ g T) ∧
  (∀ n g, At F n g → ∀ r t, r ∈ₘ C → t ∈ₘ C → At K r t → Appears g r t) ∧
  (∀ p, Frac w p → (∃ a d, OP a d p ∧ ¬ EmptySet a) →
    ∃ n g T, At F n g ∧ UnitCut w T ∧ Window w C z μ ρ g T ∧ ¬ p ∈ₘ T)

def Persistent (C μ F p t : M) := ∀ n g, At F n g → Found C μ g p t
def Event (C z μ F i t : M) :=
  t ∈ₘ C ∧ ∃ p, Threshold z i p ∧ Persistent C μ F p t

variable {w C o Y q μ ρ K F : M}

theorem Cover.persistentNull (h : Cover w C z μ ρ K F) (Z : ZF M)
    (s : Scope w C μ z o Y q) (law : FiniteLaw w ρ (Borel w C))
    {x : Fr (⟨Z,w,s.1⟩ : Base M)} (c : Code p x) (xp : 0 < x) (x1 : x < 1) :
    ∃ B, At ρ B z ∧ ∀ t, t ∈ₘ B ↔ t ∈ₘ C ∧ Persistent C μ F p t := by
  let b : Base M := ⟨Z,w,s.1⟩
  let P (n t : M) := t ∈ₘ C ∧ ∀ g, At F n g → Found C μ g p t
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P Found High
    by_formula
  have ex : ∀ n, n ∈ₘ w → ∃ B, Borel w C B ∧ ∀ t, t ∈ₘ B ↔ P n t := by
    intro n nw
    obtain ⟨g,ng⟩ := h.1.get nw
    obtain ⟨_,_,e⟩ := (h.1.pair ng).2
    obtain ⟨B,_,r,_,f⟩ := e.bound Z s law (c.frac.mpr x1)
    exact ⟨B,(law.1.pair r).1,fun t => (f t).trans (and_congr_right fun _ =>
      ⟨fun k _ nd => h.1.uniq ng nd ▸ k,fun k => k g ng⟩)⟩
  obtain ⟨B,bb,e⟩ := Z.borelAll s.1 C P d ex
  obtain ⟨v,bv⟩ := law.1.get bb
  have eq (t : M) : t ∈ₘ B ↔ t ∈ₘ C ∧ Persistent C μ F p t := by
    rw [e t]
    exact and_congr_right fun tc => ⟨fun k n g ng => (k n (h.1.pair ng).1).2 g ng,
      fun k n _ => ⟨tc,k n⟩⟩
  refine ⟨B,law_zero_test Z s.2.2.2.1 law bv ?_,eq⟩
  intro a fp pos av
  obtain ⟨y,cy⟩ := codeFrac b fp
  have yp := cy.positive.mp pos
  have small : x*y < 1 := lt_of_le_of_lt
    ((mul_le_mul_of_nonneg_right x1.le (Fr.nn y)).trans (one_mul y).le) (cy.frac.mp fp)
  obtain ⟨r,cr⟩ := codeEx (x*y)
  obtain ⟨n,g,T,ng,ht,e',nt⟩ := h.2.2 r (cr.frac.mpr small) (cr.positive.mpr (Fr.mulPos xp yp))
  obtain ⟨D,u,du,pr,sel⟩ := e'.bound Z s law (c.frac.mpr x1)
  have bd : Sub B D := fun t tb => (sel t).mpr
    ⟨((eq t).mp tb).1,((eq t).mp tb).2 n g ng⟩
  obtain ⟨l,lt,prod⟩ := pr a (law.mono Z s.1 bv du bd a av)
  have good : Good b T := ht
  obtain ⟨l',cl⟩ := codeFrac b (ht.1 _ lt)
  exact nt (good.mem cr ⟨l,lt,cl⟩ ((c.prod cy cl).mp prod))

theorem Cover.eventNull (h : Cover w C z μ ρ K F) (Z : ZF M)
    (s : Scope w C μ z o Y q) (law : FiniteLaw w ρ (Borel w C)) {i : M} (iw : i ∈ₘ w) :
    ∃ B, At ρ B z ∧ ∀ t, t ∈ₘ B ↔ Event C z μ F i t := by
  let n : N (⟨Z,w,s.1⟩ : Base M) := ⟨i,iw⟩
  have hz := s.2.2.2.1
  obtain ⟨p,tp⟩ := thresholdEx n hz
  obtain ⟨B,b,e⟩ := h.persistentNull Z s law (tp.code n hz) (thresholdPos n) (thresholdOne n)
  exact ⟨B,b,fun t => (e t).trans (and_congr_right fun _ =>
    ⟨fun k => ⟨p,tp,k⟩,fun ⟨_,tf,k⟩ => Threshold.unique n tf tp ▸ k⟩)⟩
end
end IU845
