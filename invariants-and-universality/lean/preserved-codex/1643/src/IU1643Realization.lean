import IU1643Generic
import IUPrintedBoundingNumber

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL InvariantsUniversality.Chapter1
abbrev A := Label (ℵ₁ : Cardinal.{0})
abbrev Family (D : Book) := A → RealName D

local instance : Nonempty A := mk_ne_zero_iff.mp (by rw [label_card]; exact (aleph_pos _).ne')
local instance : Nonempty I := mk_ne_zero_iff.mp (by
  rw [label_card]; exact ((aleph_pos _).trans (lt_succ _)).ne')

def genericName (D : Book) (i : I) : RealName D := ⟨Digit i,generic_real D i⟩
local instance (D : Book) : Nonempty (RealName D) :=
  ⟨genericName D (Classical.arbitrary I)⟩

def Trace (M : Set V) (α : Type) := (encode α) ⁻¹' M

variable {D : Book} {M : Set V} {G : Set P}

def Reads (G : Set P) (f : RealName D) (v : ℕ → ℕ) :=
  ∀ n, ∃ p ∈ G, f.val n p (v n)

theorem agreement (g : Generic D M G) {f : RealName D} {p q : P} {n a b : ℕ}
    (hp : p ∈ G) (hq : q ∈ G) (ha : f.val n p a) (hb : f.val n q b) : a = b := by
  obtain ⟨r,_,x,y⟩ := g.directed _ hp _ hq
  exact f.property.2.1 n r _ _ (f.property.2.2 _ _ _ _ ha x) (f.property.2.2 _ _ _ _ hb y)

def Digits (f : RealName D) (n : ℕ) : Set P := {p | ∃ a, f.val n p a}
def Commit (i : I) (f : RealName D) : Set P :=
  {q | ∃ t : ℕ, ∀ n ≥ t, ∀ r, Ext D ⊤ r q →
    ∀ m, Digit i n r m → ∃ l, f.val n r l ∧ l ≤ m}

theorem evaluation (g : Ground D M G) {f : RealName D} (h : ∀ n, codes (Digits f n) ∈ M) :
    ∃! v, Reads G f v := by
  have exists_digit (n : ℕ) : ∃ a, ∃ p ∈ G, f.val n p a := by
    obtain ⟨p,hp,a,ha⟩ := g.meets (h n) (by
      intro q
      obtain ⟨p,y,w,e⟩ := f.property.1 q n
      exact ⟨p,w,y,e⟩)
    exact ⟨a,p,hp,ha⟩
  choose v hv using exists_digit
  refine ⟨v,hv,fun y hy => ?_⟩
  funext n
  obtain ⟨p,hp,a⟩ := hy n
  obtain ⟨q,hq,b⟩ := hv n
  exact agreement (f := f) g.generic hp hq a b

theorem realized_domination (g : Ground D M G) {i : I} {f : RealName D}
    (dom : Dominates D i f) (h : codes (Commit i f) ∈ M)
    {u v : ℕ → ℕ} (hu : Reads G f u) (hv : Reads G (genericName D i) v) :
    printedEventuallyDominated u v := by
  obtain ⟨p,hp,t,large⟩ := g.meets h dom
  apply Filter.eventually_atTop.mpr
  refine ⟨t, fun n hn => ?_⟩
  obtain ⟨q,hq,y⟩ := hv n
  obtain ⟨r,hr,a,b⟩ := g.generic.directed _ hp _ hq
  obtain ⟨l,hl,e⟩ := large n hn r a _ ((generic_real D i).2.2 _ _ _ _ y b)
  obtain ⟨s,hs,z⟩ := hu n
  exact (agreement (f := f) g.generic hs hr z hl).trans_le e

/-- All ground family names on the trace of ω₁, including those depending
on the generic, have a single later real dominating every evaluated row. -/
def BoundedTrace (D : Book) (M : Set V) (G : Set P) :=
  (∀ f ∈ Trace M (RealName D), ∃! v, Reads G f v) ∧
  ∀ F ∈ Trace M (Family D), ∃ i ∈ Trace M I, ∃ v, Reads G (genericName D i) v ∧
    ∀ x ∈ Trace M A, F x ∈ Trace M (RealName D) ∧
      ∀ u, Reads G (F x) u → printedEventuallyDominated u v

def realRule (D : Book) (σ : Family D → I) (l : List V) : Set V :=
  let f := decode (RealName D) (l.getD 0 ∅)
  let F := decode (Family D) (l.getD 0 ∅)
  let x := decode A (l.getD 1 ∅)
  insert (encode I (σ F)) (insert (encode _ (genericName D (σ F)))
    (insert (encode _ (F x)) (insert (codes (Commit (σ F) (F x)))
      (Set.range fun n => codes (Digits f n)))))

theorem small_realRule (D : Book) (σ : Family D → I) : FiniteArity (realRule D σ) :=
  fun _ => ((((Set.countable_range _).insert _).insert _).insert _).insert _

theorem trace_domination (g : Ground D M G) (σ : Family D → I)
    (b : ∀ F x, Dominates D (σ F) (F x)) (cl : ClosedUnder M (realRule D σ)) :
    BoundedTrace D M G := by
  have eval (f : RealName D) (hf : f ∈ Trace M (RealName D)) : ∃! v, Reads G f v := by
    change encode _ f ∈ M at hf
    apply evaluation g
    intro n
    have h := cl [encode _ f] (by simp [elem,hf])
    simp only [realRule,List.getD_cons_zero,decode_encode] at h
    exact h (Or.inr (Or.inr (Or.inr (Or.inr ⟨n,rfl⟩))))
  refine ⟨eval,?_⟩
  intro F hF
  change encode _ F ∈ M at hF
  have h := cl [encode _ F] (by simp [elem,hF])
  simp only [realRule,List.getD_cons_zero,decode_encode] at h
  obtain ⟨v,hv,_⟩ := eval (genericName D (σ F)) (h (Or.inr (Or.inl rfl)))
  refine ⟨σ F,h (Or.inl rfl),v,hv,?_⟩
  intro x hx
  change encode _ x ∈ M at hx
  have e := cl [encode _ F,encode _ x] (by simp [elem,hF,hx])
  simp only [realRule,List.getD_cons_succ,List.getD_cons_zero,decode_encode] at e
  exact ⟨e (Or.inr (Or.inr (Or.inl rfl))),fun u hu =>
    realized_domination g (b F x) (e (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hu hv⟩

end
end InvariantsUniversality.FixedMoving.Iteration
