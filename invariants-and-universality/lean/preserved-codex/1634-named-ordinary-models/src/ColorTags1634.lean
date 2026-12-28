import UpperColor1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {a b C H F T x y z t R E Y i j : ZFSet.{u}}

def TopTag (x y t : ZFSet.{u}) :=
  (t = x ∧ Within x y) ∨ (t = y ∧ Within y x)

theorem top_tag (o : OrdinalSet b) (i : x ∈ b) (j : y ∈ b) :
    ∃ t ∈ b, TopTag x y t :=
  (larger o i j).elim (fun h => ⟨_,i,.inl ⟨rfl,h⟩⟩) (fun h => ⟨_,j,.inr ⟨rfl,h⟩⟩)

theorem tag_unique (h : TopTag x y i) (k : TopTag x y j) : i = j := by
  have eq (u : Within x y) (v : Within y x) : x = y := by
    rcases u with h|e
    · rcases v with t|e
      · exact (mem_asymm h t).elim
      exact e
    exact e.symm
  rcases h with ⟨rfl,u⟩|⟨rfl,u⟩ <;> rcases k with ⟨rfl,v⟩|⟨rfl,v⟩
  · rfl
  · exact eq u v
  · exact (eq v u).symm
  rfl

def Tagging (b H T : ZFSet.{u}) :=
  IsFunc b b T ∧ ∀ i j x y t z, pair i x ∈ T → pair j y ∈ T → TopTag x y t →
    pair (pair i j) z ∈ H → Within t z

include U in
theorem tag_table (c : Charts M a b F) (o : OrdinalSet a) (k : Below M (prod a (prod a a)) a)
    (n : ¬ Below M b a) (hm : H ∈ M) (h : IsFunc (prod b b) b H) (e : Below M b b) :
    ∃ T ∈ M, Tagging b H T := by
  let Q := relation b b (BoundedBox b H)
  have w := two hm hm
  have v := (w.cons c.high).cons c.high
  have m : Q ∈ M := relation_mem U c.high c.high w (by unfold BoundedBox Within; space_def U v)
  obtain ⟨T,tm,f,g⟩ := space_pick U c.high c.high m (by
    intro i t
    obtain ⟨j,l,a⟩ := bounded_box U c o k n hm h t
    exact ⟨_,l,rel_mem.mpr ⟨t,l,a⟩⟩) c.ord c.high e
  refine ⟨T,tm,f,?_⟩
  intro i j x y t z r s l d
  obtain ⟨i',x',aa⟩ := rel_mem.mp (g r)
  obtain ⟨j',y',bb⟩ := rel_mem.mp (g s)
  have u := (pair_mem_prod.mp (h.1 d)).2
  have p : Within t x ∧ Within t y := by
    rcases l with ⟨rfl,e⟩|⟨rfl,e⟩
    · exact ⟨.inr rfl,e⟩
    exact ⟨e,.inr rfl⟩
  have tb : t ∈ b := l.elim (fun q => q.1.symm ▸ x') (fun q => q.1.symm ▸ y')
  rcases larger c.ord i' j' with q|q
  · exact p.1.chain c.ord tb (aa _ i' _ j' (.inr rfl) q _ u d)
  exact p.2.chain c.ord tb (bb _ i' _ j' q (.inr rfl) _ u d)

end IU1634.Internal
