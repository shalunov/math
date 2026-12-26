import TensorOutput1636

/-! Independent Cantor columns by the finite cylinder test. For each
finite sum one term is separated from every other term locally. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary
open Steps IU1633
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (hr : Bijection r)

theorem diff_bit {x y : A} (he : ¬ p ⊓ x ≤ p ⊓ y) :
    ∃ b : A, ⊥ < b ∧ b ≤ p ∧ b ≤ x ∧ b ≤ yᶜ := by
  refine ⟨p ⊓ x ⊓ yᶜ,?_,inf_le_left.trans inf_le_left,inf_le_left.trans inf_le_right,inf_le_right⟩
  apply lt_of_le_not_ge bot_le
  intro hb
  have h := le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr hb)
  rw [compl_compl] at h
  exact he (le_inf inf_le_left h)

include hr in
theorem split_bit {i j : V} (hne : i ≠ j) (hn : ⊥ < p) :
    ∃ b : A, ⊥ < b ∧ b ≤ p ∧ ∃ n d, b ≤ lit (r i n) d ∧ b ≤ (lit (r j n) d)ᶜ := by
  have h : ¬∀ n, p ⊓ r i n = p ⊓ r j n := fun he => hn.ne' (hr.1 i j hne p he)
  obtain ⟨n,e⟩ := not_forall.mp h
  by_cases h' : p ⊓ r i n ≤ p ⊓ r j n
  · obtain ⟨b,hb,bp,hj,hi⟩ := diff_bit (fun h => e (le_antisymm h' h))
    exact ⟨b,hb,bp,n,false,hi,by simpa [lit] using hj⟩
  obtain ⟨b,hb,bp,hi,hj⟩ := diff_bit h'
  exact ⟨b,hb,bp,n,true,hi,hj⟩

abbrev Cell := Finset (ℕ × Bool)
def holds (x : RealName A) (s : Cell) : A := ⨅ a : s, lit (x a.val.1) a.val.2

theorem holds_iff {s : Cell} {x : RealName A} :
    q ≤ holds x s ↔ ∀ a ∈ s, q ≤ lit (x a.1) a.2 :=
  ⟨fun h a ha => h.trans (iInf_le (fun a : s => lit (x a.val.1) a.val.2) ⟨a,ha⟩),
    fun h => le_iInf fun a => h a a.property⟩

include hr in
theorem isolate {i : V} {s : Finset V} (hi : i ∉ s) (hn : ⊥ < q) :
    ∃ b : A, ⊥ < b ∧ b ≤ q ∧ ∃ t : Cell, b ≤ holds (r i) t ∧
      ∀ j ∈ s, b ≤ (holds (r j) t)ᶜ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,hn,le_rfl,∅,holds_iff.mpr (by simp),by simp⟩
  | @insert j s _ ih =>
    rw [Finset.mem_insert,not_or] at hi
    obtain ⟨b,hb,bq,t,ht,hs⟩ := ih hi.2
    obtain ⟨c,hc,cb,n,d,hin,hjn⟩ := split_bit hr hi.1 hb
    refine ⟨_,hc,cb.trans bq,insert (n,d) t,holds_iff.mpr ?_,?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hin
      exact cb.trans (holds_iff.mp ht a ha)
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact hjn.trans (compl_le_compl (holds_iff.mp le_rfl (n,d) (Finset.mem_insert_self ..)))
      exact (cb.trans (hs k hk)).trans (compl_le_compl
        (holds_iff.mpr fun a ha => holds_iff.mp le_rfl a (Finset.mem_insert_of_mem ha)))

def cell := (exists_surjective_nat Cell).choose
def column (r : V → RealName A) (i : V) : Y A := asY (fun n => holds (r i) (cell n))
def columns (r : V → RealName A) := Finsupp.linearCombination K (column r)
@[simp] theorem column_at (i : V) : columns r (basis i) = column r i := by
  rw [columns,basis,Finsupp.linearCombination_single,one_smul]

theorem vanishes (u : W V) (n : ℕ)
    (h : ∀ j ∈ u.support, q ≤ (holds (r j) (cell n))ᶜ) : mask q (columns r u) n = 0 := by
  induction u using span_ind with
  | zero => rw [map_zero,mask_zero]; rfl
  | step i v hi ih =>
    rw [supp hi] at h
    rw [map_add,column_at,mask_add,Pi.add_apply,ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),
      add_zero]
    change q ⊓ holds (r i) (cell n) = ⊥
    exact disjoint_iff.mp (le_compl_iff_disjoint_right.mp (h i (Finset.mem_insert_self ..)))

def colors : W V →ₗ[K] Section (output hr) := (liftY hr).comp (columns r)
theorem independent_colors : Section.Independent (colors hr) := by
  intro q hn u
  induction u using span_ind with
  | zero => exact fun _ => rfl
  | step i v hi _ =>
    intro he
    obtain ⟨b,hb,bq,t,ht,hs⟩ := isolate hr hi hn
    obtain ⟨n,rfl⟩ := (show Function.Surjective cell from (exists_surjective_nat Cell).choose_spec) t
    have g := (matchY hr _ _ _).mp (bq.trans he)
    change mask b (readY r (writeY hr (columns r (basis i+v)))) = mask b (readY r (out hr).unit) at g
    rw [read_write,out_zero,map_add,column_at,mask_add,mask_zero] at g
    have e := congrFun g n
    rw [Pi.add_apply,vanishes v n hs,add_zero] at e
    exact (hb.not_ge ((inf_eq_left.mpr ht).ge.trans_eq e)).elim

end IU.Model1636.Hosts.Binary
