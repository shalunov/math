import IU631Necessity
import IU631Single
open IU16410 IU823FO
open IU823 (U TransitiveZF RealM om)
open IU1082 (nat real)
open IU631 (C Q K X Tag QuotM q)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631FO
universe u
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
namespace Presentation
open IUActualGroundForcing.Membership (Term)
open IU823 (Fm)
abbrev Carrier (L : U) := {x : U // x ∈ L}
def belongs (x y : Carrier L) := x.val ∈ y.val


def fitsEnv (v : List U) (s : ℕ → Carrier L) :=
  ∀ n, n < v.length → v.getD n ∅ = (s n).val

theorem cons {v : List U} {s : ℕ → Carrier L} (e : fitsEnv v s) (x : Carrier L) :
    fitsEnv (x.val :: v) (push x s) := by
  rintro (_|n) h
  · rfl
  · simpa [List.getD,push] using e n (by simpa using h)

def params (n : ℕ) (s : ℕ → Carrier L) := List.ofFn (fun i : Fin n => (s i.val).val)

theorem paramsMem (n) (s : ℕ → Carrier L) : ∀ x ∈ params n s, x ∈ L := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (s _).property

theorem paramsFit (n) (s : ℕ → Carrier L) : fitsEnv (params n s) s := by
  intro i hi
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  simp [params]

def tr : Formula → Fm
  | .eq i j => .eq (.var i) (.var j)
  | .mem i j => .mem (.var i) (.var j)
  | .bot => .neg (.eq (.var 0) (.var 0))
  | .imp a b => .imp (tr a) (tr b)
  | .all p => .all (tr p)

def width : Formula → ℕ
  | .eq i j | .mem i j => max i j + 1
  | .bot => 1
  | .imp a b => max (width a) (width b)
  | .all p => width p

theorem scope (p : Formula) {n} (h : width p ≤ n) : (tr p).Scoped n := by
  induction p generalizing n with
  | eq i j | mem i j =>
    simp only [width] at h
    change (decide (i < n) && decide (j < n)) = true
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq]
    omega
  | bot =>
    change (decide (0 < n) && decide (0 < n)) = true
    simp [width] at *
    omega
  | imp p q ip iq =>
    exact Bool.and_eq_true_iff.mpr ⟨ip (le_trans (le_max_left _ _) h),
      iq (le_trans (le_max_right _ _) h)⟩
  | all p ih => exact ih (show width p ≤ n+1 from Nat.le_succ_of_le h)

theorem semantic (p : Formula) {s : ℕ → Carrier L} {v : List U} (e : fitsEnv v s)
    (h : width p ≤ v.length) : (tr p).eval L v ↔ p.holds belongs s := by
  induction p generalizing v s with
  | eq i j =>
    change v.getD i ∅ = v.getD j ∅ ↔ s i = s j
    unfold width at h
    rw [e i (by omega),e j (by omega),Subtype.ext_iff]
  | mem i j =>
    change v.getD i ∅ ∈ v.getD j ∅ ↔ (s i).val ∈ (s j).val
    unfold width at h
    rw [e i (by omega),e j (by omega)]
  | bot => exact iff_of_false (fun k => k rfl) id
  | imp p q ip iq =>
    exact imp_congr (ip e (le_trans (le_max_left _ _) h)) (iq e (le_trans (le_max_right _ _) h))
  | all p ih =>
    have eq (x : Carrier L) := ih (cons e x) (show width p ≤ (x.val::v).length from
      Nat.le_succ_of_le h)
    exact ⟨fun k x => (eq x).mp (k _ x.property),fun k x hx => (eq ⟨x,hx⟩).mpr (k _)⟩

theorem separate (Z : TransitiveZF L) (p : Formula) (s : ℕ → Carrier L) (a : Carrier L) :
    ∃ b, ∀ x, belongs x b ↔ belongs x a ∧ p.holds belongs (push x s) := by
  have h : width p ≤ (params (width p) s).length + 1 := by simp [params]
  obtain ⟨b,hb,f⟩ := Z.sep a.property _ (paramsMem (width p) s) (tr p) (scope p h)
  exact ⟨⟨b,hb⟩,fun x => (f x.val).trans
    (and_congr_right fun _ => semantic p (cons (paramsFit _ s) x) h)⟩

theorem replaceScheme (Z : TransitiveZF L) (p : Formula) (s : ℕ → Carrier L) (a : Carrier L)
    (k : ∀ x, belongs x a → ∃ y, p.holds belongs (push y (push x s)) ∧
      ∀ z, p.holds belongs (push z (push x s)) → z = y) :
    ∃ b, ∀ y, belongs y b ↔ ∃ x, belongs x a ∧ p.holds belongs (push y (push x s)) := by
  let v := params (width p) s
  have h : width p ≤ v.length + 2 := by simp [v,params]
  have eq (x y : Carrier L) :
      (tr p).Realize L (y.val :: x.val :: v) ↔ p.holds belongs (push y (push x s)) := by
    have hv : ∀ t ∈ y.val :: x.val :: v, t ∈ L := by
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl|rfl|u
      · exact y.property
      · exact x.property
      · exact paramsMem _ _ _ u
    exact (Z.truth hv (scope p h)).trans (semantic p (cons (cons (paramsFit _ s) x) y) h)
  obtain ⟨b,hb,f⟩ := Z.replacement _ a.property v (paramsMem _ _) (tr p) (scope p h) (by
    intro t ht
    let x : Carrier L := ⟨t,Z.transitive ht a.property⟩
    obtain ⟨y,hy,u⟩ := k x ht
    exact ⟨y.val,⟨y.property,(eq x y).mpr hy⟩,
      fun z hz => congrArg Subtype.val (u ⟨z,hz.1⟩ ((eq x _).mp hz.2))⟩)
  refine ⟨⟨b,hb⟩,fun y => (f y.val).trans ?_⟩
  constructor
  · rintro ⟨_,t,ht,hy⟩
    exact ⟨⟨t,Z.transitive ht a.property⟩,ht,(eq _ y).mp hy⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨y.property,_,hx,(eq x y).mpr hy⟩

end Presentation
end IU631FO
