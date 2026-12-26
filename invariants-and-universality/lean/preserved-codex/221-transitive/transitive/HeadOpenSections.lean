import HeadLocalCapture

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

abbrev arrayBox (A : SortM Z I) := (maps A (reals Z)).toBox
abbrev Near (e : Numbering A) (k : ℕ) (x y : Samples A) := arr y ∈ cylinder e k x

theorem near_self (e : Numbering A) (k : ℕ) (x : Samples A) : Near e k x x :=
  fun _ _ _ _ => rfl

theorem near_mono {e : Numbering A} {k l : ℕ} {r t : Samples A} (h : Near e l r t)
    (le : k ≤ l) : Near e k r t :=
  through le (near_self e k r) h

theorem near_symm {e : Numbering A} {k : ℕ} {r t : Samples A} (h : Near e k r t) :
    Near e k t r := fun i hi j hj => (h i hi j hj).symm

theorem near_trans {e : Numbering A} {k : ℕ} {r t u : Samples A}
    (h : Near e k r t) (g : Near e k t u) : Near e k r u := through le_rfl h g

theorem open_typical (e : Numbering A) (P : ℕ → Samples A → Prop)
    (d : D ((N Z).prod (arrayBox A)) (fun t => P t.1 t.2))
    (op : ∀ n r, P n r → ∃ k, ∀ t, Near e k r t → P n t)
    (dense : ∀ n k r, ∃ t, Near e k r t ∧ P n t) :
    Typically e .category (fun r => ∀ n, P n r) := by
  let B := arrayBox A
  let T := (N Z).prod ((N Z).prod B)
  have n := V.fst (N Z) ((N Z).prod B)
  have v := V.snd (N Z) ((N Z).prod B)
  have k : Num T (fun t => t.2.1) := (V.fst (N Z) B).comp (r:=Prod.snd) v
  have r := (V.snd (N Z) B).comp (r:=Prod.snd) v
  have near := codedCylinder e (r:=Prod.snd)
    (s:=fun t : (ℕ × ℕ × Samples A) × Samples A => t.1.2.2)
    (V.snd T B) (r.up B) (k.up B)
  have test := d.comp (r:=fun t : (ℕ × ℕ × Samples A) × Samples A => (t.1.1,t.2))
    ((n.up B).pairing (V.snd T B))
  obtain ⟨w,hw,h⟩ := (D.each B (near.imp test)).set
  refine ⟨⟨w,hw⟩,(category_test _ _).mpr ?_,?_⟩
  · intro m l a
    obtain ⟨b,hb,p⟩ := dense m l a
    obtain ⟨j,hj⟩ := op m b p
    exact ⟨b,hb,j,b,(h _).mpr ⟨(m,j,b),hj,rfl⟩,near_self _ _ _⟩
  · intro a ha m
    obtain ⟨l,b,hb,ab⟩ := ha m
    obtain ⟨⟨i,j,u⟩,ok,eq⟩ := (h _).mp hb
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_injective eq
    obtain ⟨e₃,e₄⟩ := ZFSet.pair_injective e₂
    obtain rfl := IU1082.nat_injective (show nat i = nat m from e₁)
    obtain rfl := IU1082.nat_injective (show nat j = nat l from e₃)
    obtain rfl := (maps A (reals Z)).inj (show B.c u = B.c b from e₄)
    exact ok a ab

variable {J : Type} {B : SortM Z J}

/-- A coded open-section argument restricted throughout to arrays in M.
A single code controls the outer exception. Inner codes may depend on r. -/
theorem open_sections (e : Numbering A) (d : Numbering B)
    (P : ℕ → Samples A → Samples B → Prop)
    (code : D (((N Z).prod (arrayBox A)).prod (arrayBox B)) (fun t => P t.1.1 t.1.2 t.2))
    (op : ∀ n r u, P n r u → ∃ k, ∀ t v, Near e k r t → Near d k u v → P n t v)
    (dense : ∀ n k r u, ∃ t v, Near e k r t ∧ Near d k u v ∧ P n t v) :
    Typically e .category (fun r => Typically d .category (fun u => ∀ n, P n r u)) := by
  let Q := fun (m : ℕ) r => ∃ u, Near d (lengthAt m.unpair.2) (pt d m.unpair.2) u ∧
    P m.unpair.1 r u
  let E := arrayBox A
  let F := arrayBox B
  let T := (N Z).prod E
  have m : Num (T.prod F) (fun t => t.1.1) := (V.fst (N Z) E).up F
  have r := (V.snd (N Z) E).up F
  have u := V.snd T F
  have h := codedCylinder d (r:=Prod.snd)
    (s:=fun t : (ℕ × Samples A) × Samples B => pt d t.1.1.unpair.2)
    u (codedCentre d m.right.right) m.right.left
  have test := code.comp (r:=fun t : (ℕ × Samples A) × Samples B =>
      ((t.1.1.unpair.1,t.1.2),t.2)) ((m.left.v.pairing r).pairing u)
  have cq : D T (fun t => Q t.1 t.2) := D.some F (h.and test)
  have oq (n : ℕ) (a : Samples A) (ha : Q n a) : ∃ k, ∀ t, Near e k a t → Q n t := by
    obtain ⟨b,hb,p⟩ := ha
    obtain ⟨k,hk⟩ := op _ _ _ p
    exact ⟨k,fun t ht => ⟨b,hb,hk t b ht (near_self _ _ _)⟩⟩
  have dq (n k : ℕ) (a : Samples A) : ∃ t, Near e k a t ∧ Q n t := by
    obtain ⟨t,v,ht,hv,p⟩ := dense n.unpair.1 (max k (lengthAt n.unpair.2)) a (pt d n.unpair.2)
    exact ⟨t,near_mono ht (le_max_left _ _),v,near_mono hv (le_max_right _ _),p⟩
  obtain ⟨w,hw,hq⟩ := open_typical e Q cq oq dq
  refine ⟨w,hw,fun a ha => open_typical d (fun n => P n a) ?_ ?_ ?_⟩
  · exact code.comp (r:=fun t : ℕ × Samples B => ((t.1,a),t.2))
      (((V.fst (N Z) F).pairing (V.const (E.mem a))).pairing (V.snd (N Z) F))
  · intro n b p
    obtain ⟨k,hk⟩ := op _ _ _ p
    exact ⟨k,fun v hv => hk a v (near_self _ _ _) hv⟩
  · intro n k b
    obtain ⟨l,hl⟩ := approxCentre d (arr b) k
    have g := hq a ha (Nat.pair n (Nat.pair k l))
    simp only [Q,pt,lengthAt,Nat.unpair_pair] at g
    obtain ⟨v,hv,p⟩ := g
    exact ⟨v,near_trans (near_symm hl) hv,p⟩

end InternalRHead
