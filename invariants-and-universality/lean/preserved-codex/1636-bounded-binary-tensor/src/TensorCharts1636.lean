import TensorUniversal1636

/-! Countably many charts for finite subsets of pairs of Cantor reals.
The key of a point is the first basic rectangle separating it from the
other points of the finite set. Chart indices are finite sets of keys. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary.Chart
open Steps IU1632 IU1633 RealCount IU1645 TG
open scoped Classical
abbrev Page (A I : Type) := I → Fin 2 → RealName A
abbrev Sheet := Finset ℕ
abbrev Rect := Cell × Cell
def rect := (exists_surjective_nat Rect).choose
variable {A I M : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (hr : Bijection r)

def row (r : V → RealName A) (a : J) := duo (r a.1) (r a.2)
def data (r : V → RealName A) (a : I → J) : Page A I := fun i => row r (a i)
def Trace (r : V → RealName A) (p : A) (x : Page A I) (a : I → J) :=
  ∀ i d, Agree p (x i d) (row r (a i) d)

variable {x : Page A I} {a : I → J}
theorem Trace.down (hx : Trace r p x a) (h : q ≤ p) :
    Trace r q x a := fun i d => restrictAgree (hx i d) h

include hr in
theorem Trace.unique {b : I → J} (hx : Trace r p x a) (hy : Trace r p x b)
    (hn : ⊥ < p) : a=b := by
  funext i
  have sep {v w : V} (h : Agree p (r v) (r w)) : v = w := by
    by_contra ne
    exact hn.ne' (hr.1 v w ne p h)
  apply Prod.ext
  · exact sep (fun n => ((hx i 0 n).symm.trans (hy i 0 n)))
  · exact sep (fun n => ((hx i 1 n).symm.trans (hy i 1 n)))

include hr in
theorem trace_cases [Finite I] (x : Page A I) {b : A}
    (h : ∀ q ≤ p, ∀ a, Trace r q x a → q ≤ b) : p ≤ b := by
  let _ : Nonempty V := Cardinal.mk_ne_zero_iff.mp
    ((Cardinal.mk_ord_toType lam).trans_ne (ne_of_gt (Cardinal.aleph0_pos.trans uncountable_lam)))
  let y (v : I × Fin 2) := reindex r hr (x v.1 v.2)
  refine casesTuple (Equiv.refl V) p y fun q hq f hf =>
    h q hq (fun i => (f (i,0),f (i,1))) fun i d => ?_
  have e := below.mp (show q ≤ coincide (x i d) (r (f (i,d))) from (hf (i,d)).piece)
  rcases (show ∀ t : Fin 2, t=0 ∨ t=1 by decide) d with rfl|rfl <;> exact e

def inside (x : Fin 2 → RealName A) (n : ℕ) : A :=
  holds (x 0) (rect n).1 ⊓ holds (x 1) (rect n).2
def alone (x : Page A I) (i : I) (n : ℕ) : A :=
  inside (x i) n ⊓ ⨅ j : {j : I // j ≠ i}, (inside (x j) n)ᶜ
def first (x : Page A I) (i : I) (n : ℕ) : A :=
  alone x i n ⊓ ⨅ k : Fin n, (alone x i k)ᶜ
def domain {s : Sheet} (x : Page A s) : A := ⨅ i, first x i i.val

def Same (p a b : A) := ∀ q ≤ p, q ≤ a ↔ q ≤ b
namespace Same
variable {a b c d : A}
theorem of_inf (h : p ⊓ a = p ⊓ b) : Same p a b := by
  intro q hq
  exact ⟨fun e => (le_inf hq e).trans (h.le.trans inf_le_right),
    fun e => (le_inf hq e).trans (h.ge.trans inf_le_right)⟩
theorem neg (h : Same p a b) : Same p aᶜ bᶜ := by
  intro q hq
  rw [le_compl_iff_disjoint_right,le_compl_iff_disjoint_right,disjoint_iff_inf_le,disjoint_iff_inf_le]
  exact ⟨fun e => (le_inf inf_le_left ((h _ (inf_le_left.trans hq)).mpr inf_le_right)).trans e,
    fun e => (le_inf inf_le_left ((h _ (inf_le_left.trans hq)).mp inf_le_right)).trans e⟩
theorem meet (h : Same p a b) (g : Same p c d) : Same p (a ⊓ c) (b ⊓ d) := by
  intro q hq
  rw [le_inf_iff,le_inf_iff,h q hq,g q hq]
end Same

theorem same_holds {z w : RealName A} (h : Agree p z w) (s : Cell) :
    Same p (holds z s) (holds w s) := by
  intro q hq
  rw [holds_iff,holds_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  unfold lit
  split
  · exact Same.of_inf (h _) _ hq
  exact (Same.of_inf (h _)).neg _ hq

theorem first_eq {y : Page A M} (e : I ≃ M)
    (h : ∀ i d, Agree p (x i d) (y (e i) d)) (i : I) (n : ℕ) :
    Same p (first x i n) (first y (e i) n) := by
  have c (j : I) (k : ℕ) : Same p (inside (x j) k) (inside (y (e j)) k) :=
    (same_holds (h j 0) _).meet (same_holds (h j 1) _)
  have u (k : ℕ) : Same p (alone x i k) (alone y (e i) k) := by
    refine (c i k).meet ?_
    intro q hq
    rw [le_iInf_iff,le_iInf_iff]
    constructor
    · rintro hx ⟨j,hj⟩
      obtain ⟨l,rfl⟩ := e.surjective j
      exact ((c l k).neg q hq).mp (hx ⟨l,fun he => hj (congrArg e he)⟩)
    · rintro hy ⟨j,hj⟩
      exact ((c j k).neg q hq).mpr (hy ⟨e j,e.injective.ne hj⟩)
  refine (u n).meet ?_
  intro q hq
  rw [le_iInf_iff,le_iInf_iff]
  exact forall_congr' fun k => (u k).neg _ hq

theorem first_unique {m n : ℕ} {i : I} (hn : ⊥ < p) (hm : p ≤ first x i m)
    (hk : p ≤ first x i n) : m = n := by
  have lt {a b : ℕ} (ha : p ≤ first x i a) (hb : p ≤ first x i b) (e : a < b) : False := by
    have h := (le_iInf_iff.mp (hb.trans inf_le_right)) (⟨a,e⟩ : Fin b)
    exact hn.not_ge (disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp h)
      |>.trans' (le_inf le_rfl (ha.trans inf_le_left)))
  exact le_antisymm (le_of_not_gt (lt hk hm)) (le_of_not_gt (lt hm hk))

theorem different {i j : I} {n : ℕ} (hn : ⊥ < p) (hi : p ≤ alone x i n)
    (hj : p ≤ inside (x j) n) : i = j := by
  by_contra he
  have h := (le_iInf_iff.mp (hi.trans inf_le_right)) (⟨j,Ne.symm he⟩ : {j : I // j ≠ i})
  exact hn.not_ge (disjoint_iff_inf_le.mp (le_compl_iff_disjoint_right.mp h)
    |>.trans' (le_inf le_rfl hj))

theorem valid_inj {s : Sheet} {x : Page A s} {a : s → J} (hn : ⊥ < p)
    (hd : p ≤ domain x) (ha : Trace r p x a) : Function.Injective a := by
  intro i j eq
  have hi : p ≤ alone x i i.val := (le_iInf_iff.mp hd i).trans inf_le_left
  have hh (d : Fin 2) : Agree p (x i d) (x j d) := by
    have g := ha i d
    rw [eq] at g
    exact fun n => (g n).trans (ha j d n).symm
  exact different hn hi (((same_holds (hh 0) _).meet (same_holds (hh 1) _)) p le_rfl |>.mp
    (hi.trans inf_le_left))

end IU.Model1636.Hosts.Binary.Chart
