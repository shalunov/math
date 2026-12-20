module
public import SKGevrey

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
variable {k l : ℕ} {xs ys : List (HistoryTerm n)} {Γ β : ℝ}

theorem verify_enlarge (u : T ⊆ S) {t : HistoryTerm n} (h : verifiedTerm T k t) :
    verifiedTerm S k t :=
  ⟨h.1,h.2.1,rooted_mono u h.2.2.1,support_mono (reached_mono u _) h.2.2.2⟩

def costed (S : Finset (Fin n)) (k : ℕ) (xs : List (HistoryTerm n)) :=
  (∀ x ∈ xs, verifiedTerm S k x) ∧
  ∀ qs j, rooted S qs → qs.length ≤ j →
    positions xs (fun t => charge false S (t.edges++qs)) ≤
      massRate false S.card j k * charge false S qs

theorem costed_word (hn : 0 < n) (u : T ⊆ S) (w : Word T) :
    costed S w.order (historiesOf w) :=
  ⟨fun t m => verify_enlarge u (verify_history w t m),charged_history hn false u w⟩

theorem costed_cross (a : costed S k xs) (b : costed S l ys) :
    costed S (k+l) (crossTerms xs ys) := by
  constructor
  · intro t m
    obtain ⟨x,hx,p⟩ := List.mem_flatMap.mp m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp p
    exact verify_merge (a.1 _ hx) (b.1 _ hy)
  · intro qs j h hj
    rw [pos_cross,pos_comm,rate_split,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.2 _ _ h hj) (rate_nn ..))
    rw [← pos_left]
    apply pos_le
    intro t m
    have v := b.1 t m
    simp only [mergeTerms,List.append_assoc]
    exact a.2 (t.edges++qs) (j+l) (root_append v.2.2.1 h)
      (by rw [List.length_append];have := v.1;omega)

theorem costed_total (a : costed S k xs) :
    positions xs (fun t => charge false S t.edges) ≤ allRate S.card k := by
  have v := a.2 [] 0 (by rw [rooted];trivial) le_rfl
  have z : charge false S [] = 1 := by simp [charge,freshSites,reached]
  rw [z,mul_one] at v
  simpa only [List.append_nil,allRate] using v.trans (rate_all ..)

theorem realize_cross (Γ : ℝ) (J : Bonds n) (xs ys : List (HistoryTerm n)) :
    positions (crossTerms xs ys) (termValue Γ J) =
      positions xs (termValue Γ J) * positions ys (termValue Γ J) := by
  rw [pos_cross]
  simp only [term_product,pos_left,pos_right]

def join4 (u a b v : HistoryTerm n) :=
  mergeTerms (mergeTerms u (mergeTerms a b)) v

def combine4 (u a b v : List (HistoryTerm n)) :=
  crossTerms (crossTerms u (crossTerms a b)) v

theorem pos_four {M : Type} [AddCommMonoid M] (u a b v : List (HistoryTerm n))
    (f : HistoryTerm n → M) :
    positions (combine4 u a b v) f = positions u (fun x => positions a (fun y =>
      positions b (fun z => positions v (fun w => f (join4 x y z w))))) := by
  simp only [combine4,join4,pos_cross]

variable {R : Finset (Fin n)}
def fourProd (Γ : ℝ) (u : Word S) (a : Word T) (b : Word R) (v : Word S) (J : Bonds n) :=
  u.eval Γ J * (a.eval Γ J * b.eval Γ J) * v.eval Γ J

theorem assemble_four (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (u : Word S) (a : Word T) (b : Word R) (v : Word S) (ht : T ⊆ S) (hr : R ⊆ S) :
    let xs := combine4 (historiesOf u) (historiesOf a) (historiesOf b) (historiesOf v)
    costed S (u.order+(a.order+b.order)+v.order) xs ∧
    averaged Γ β (fourProd Γ u a b v) = positions xs (termMean Γ β) := by
  have h := costed_cross (costed_cross (costed_word hn (Finset.Subset.refl S) u)
    (costed_cross (costed_word hn ht a) (costed_word hn hr b)))
    (costed_word hn (Finset.Subset.refl S) v)
  have q := (list_mean hg hb _ h.1).2
  simp only [realize_cross,realize] at q
  exact ⟨h,q⟩

-- REPORTS
end SK
end
end
#check SK.verify_enlarge
#print axioms SK.verify_enlarge
#check SK.costed_word
#print axioms SK.costed_word
#check SK.costed_cross
#print axioms SK.costed_cross
#check SK.costed_total
#print axioms SK.costed_total
#check SK.realize_cross
#print axioms SK.realize_cross
#check SK.pos_four
#print axioms SK.pos_four
#check SK.assemble_four
#print axioms SK.assemble_four
