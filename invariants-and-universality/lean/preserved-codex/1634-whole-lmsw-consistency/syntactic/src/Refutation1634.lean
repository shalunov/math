import SkolemSyntax16410

/-! A finitary signed tableau in the membership language with IU16410's
definitional symbols. Terms in a substitution are closed with respect to
the binders of the question. Their variables are eigenparameters. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Syntax
open IU16410 IU16410.Hull

abbrev Theory := Test → Prop
abbrev Env := List Term
def look (s : Env) (i : Nat) := s[i]?.getD Term.empty

def subst (s : Env) : Term → Term
  | .var i => look s i
  | .pair x y => .pair (subst s x) (subst s y)
  | .app x y => .app (subst s x) (subst s y)
  | .union x => .union (subst s x)
  | .power x => .power (subst s x)
  | .empty => .empty
  | .omega => .omega
  | .omegaOne => .omegaOne
  | .omegaTwo => .omegaTwo
  | .K => .K

inductive Q where
  | eq (a b : Term)
  | mem (a b : Term)
  | bot
  | arr (p q : Test) (s : Env)
  | every (p : Test) (s : Env)
  deriving Countable

def ask (s : Env) : Test → Q
  | .eq x y => .eq (subst s x) (subst s y)
  | .mem x y => .mem (subst s x) (subst s y)
  | .bot => .bot
  | .imp p q => .arr p q s
  | .all p => .every p s

abbrev Lit := Q × Bool

/-- The forbidden finite configurations of a branch. -/
inductive Clash (T : Theory) : List Lit → Prop where
  | theory (p : Test) (s : Env) (h : T p) : Clash T [(ask s p,false)]
  | opposite (q : Q) : Clash T [(q,true),(q,false)]
  | absurd : Clash T [(.bot,true)]
  | mp (p q s) : Clash T [(.arr p q s,true),(ask s p,true),(ask s q,false)]
  | left (p q s) : Clash T [(.arr p q s,false),(ask s p,false)]
  | right (p q s) : Clash T [(.arr p q s,false),(ask s q,true)]
  | instanceOf (p s t) : Clash T [(.every p s,true),(ask (t::s) p,false)]
  | refl (a) : Clash T [(.eq a a,false)]
  | sym (a b) : Clash T [(.eq a b,true),(.eq b a,false)]
  | trans (a b c) : Clash T [(.eq a b,true),(.eq b c,true),(.eq a c,false)]
  | rel (a b c d) : Clash T [(.eq a c,true),(.eq b d,true),(.mem a b,true),(.mem c d,false)]
  | pair (a b c d) : Clash T [(.eq a c,true),(.eq b d,true),(.eq (.pair a b) (.pair c d),false)]
  | app (a b c d) : Clash T [(.eq a c,true),(.eq b d,true),(.eq (.app a b) (.app c d),false)]
  | union (a b) : Clash T [(.eq a b,true),(.eq (.union a) (.union b),false)]
  | power (a b) : Clash T [(.eq a b,true),(.eq (.power a) (.power b),false)]

def envBound : Env → Nat
  | [] => 0
  | t::s => max t.bound (envBound s)

def Q.bound : Q → Nat
  | .eq a b | .mem a b => max a.bound b.bound
  | .bot => 0
  | .arr _ _ s | .every _ s => envBound s

def height : List Lit → Nat
  | [] => 0
  | l::Γ => max l.1.bound (height Γ)

/-- All proof trees are finite. Only the witness rule introduces a new
eigenparameter, with a numerical freshness check on the entire sequent. -/
inductive Closed (T : Theory) : List Lit → Prop where
  | close {Γ Δ} (bad : Clash T Δ) (sub : Δ ⊆ Γ) : Closed T Γ
  | split {Γ} (q : Q) (pos : Closed T ((q,true)::Γ)) (neg : Closed T ((q,false)::Γ)) :
      Closed T Γ
  | witness {Γ p s} (occurs : (Q.every p s,false) ∈ Γ) (n : Nat) (fresh : height Γ ≤ n)
      (sub : Closed T ((ask (.var n::s) p,false)::Γ)) : Closed T Γ

def Con (T : Theory) : Prop := ¬ Closed T []

def Models (M : Sets.{0}) (T : Theory) : Prop := ∀ p, T p → ∀ v, p.eval M v

variable {M : Sets.{0}} (v : Asn M)

def asn (s : Env) : Asn M := fun i => (look s i).val M v

theorem cons_asn (t : Term) (s : Env) :
    asn v (t::s) = push (t.val M v) (asn v s) := by
  funext i
  cases i <;> rfl

theorem subst_val (s : Env) (t : Term) :
    (subst s t).val M v = t.val M (asn v s) := by
  induction t <;> simp only [subst,Term.val, *]; rfl

def holds : Q → Prop
  | .eq a b => a.val M v = b.val M v
  | .mem a b => M.mem (a.val M v) (b.val M v)
  | .bot => False
  | .arr p q s => p.eval M (asn v s) → q.eval M (asn v s)
  | .every p s => ∀ x, p.eval M (push x (asn v s))

theorem ask_holds (s : Env) (p : Test) : holds v (ask s p) ↔ p.eval M (asn v s) := by
  cases p <;> simp only [ask,holds,Test.eval,subst_val]

def fits (l : Lit) : Prop := if l.2 then holds v l.1 else ¬holds v l.1

theorem clash_false {T : Theory} (m : Models M T) {Δ} (h : Clash T Δ)
    (f : ∀ l ∈ Δ, fits v l) : False := by
  cases h <;> simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,fits,ite_true,Bool.false_eq_true,ite_false,ask_holds,
    cons_asn] at f
  all_goals try simp only [holds,Term.val] at f
  case theory p s hp => exact f (m p hp _)
  case instanceOf p s t => exact f.2 (f.1 _)
  all_goals grind

theorem asn_agree {w : Asn M} (s : Env) (h : ∀ i, i < envBound s → v i = w i) :
    asn v s = asn w s := by
  induction s with
  | nil => funext i; cases i <;> rfl
  | cons t s ih =>
    rw [cons_asn,cons_asn,Term.agree t (s:=v) (t:=w)
      (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
      ih (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]

theorem holds_agree {w : Asn M} (q : Q) (h : ∀ i, i < q.bound → v i = w i) :
    holds v q ↔ holds w q := by
  cases q with
  | eq a b | mem a b =>
    rw [holds,holds,Term.agree a (s:=v) (t:=w)
      (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
      Term.agree b (s:=v) (t:=w)
      (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]
  | bot => rfl
  | arr _ _ s | every _ s => rw [holds,holds,asn_agree v s h]

theorem within {l : Lit} {Γ : List Lit} (h : l ∈ Γ) : l.1.bound ≤ height Γ := by
  induction Γ with
  | nil => contradiction
  | cons a Γ ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem sound {T : Theory} (m : Models M T) {Γ} (d : Closed T Γ)
    (f : ∀ l ∈ Γ, fits v l) : False := by
  induction d generalizing v with
  | close h sub => exact clash_false v m h fun l hl => f l (sub hl)
  | split q _ _ hp hn =>
    by_cases e : holds v q
    · exact hp v (List.forall_mem_cons.mpr ⟨e,f⟩)
    · exact hn v (List.forall_mem_cons.mpr ⟨e,f⟩)
  | @witness Γ p s occ n fresh _ ih =>
    have neg : ¬∀ x, p.eval M (push x (asn v s)) := f _ occ
    obtain ⟨x,hx⟩ := Classical.not_forall.mp neg
    let w : Asn M := fun i => if i = n then x else v i
    have hw (l : Lit) (hl : l ∈ Γ) (i) (hi : i < l.1.bound) : v i = w i :=
      (ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi ((within hl).trans fresh)))).symm
    apply ih w
    rw [List.forall_mem_cons]
    constructor
    · change ¬holds w (ask (.var n::s) p)
      rw [ask_holds,cons_asn,← asn_agree v s (hw _ occ)]
      simpa only [Term.val,show w n = x by simp [w]] using hx
    · intro l hl
      unfold fits
      rw [← holds_agree v l.1 (hw l hl)]
      exact f l hl

theorem con_of_model {T : Theory} (m : Models M T) : Con T :=
  fun d => sound (M:=M) (fun _ => M.empty) m d (by simp)

end IU1634.Syntax
