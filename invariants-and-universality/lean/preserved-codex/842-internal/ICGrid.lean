import ICRealCodes

/-! Discrete switching argument for the responding strategy. All minima
are taken over definable subsets of the model's own omega. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

namespace NN
variable {h : ZF z w} {a b c d r s : NN h}

theorem gap (ab : a ≤ b) : ∃ c, a + c = b := by
  have : Nonempty V := ⟨z⟩
  let P := fun t => sub a.val t → ∃ u, N w u ∧ nsum z w a.val u t
  have init : P z := by
    intro az
    have eq := h.antisymm az (fun _ t => (h.empty _ t).elim)
    have p := h.sumZero a.nat
    exact ⟨z,h.zero,by rw [eq]; exact h.sumZero h.zero⟩
  have step : ∀ i j, N w i → succ i j → P i → P j := by
    intro i j ni ij ih aj
    by_cases ai : sub a.val i
    · obtain ⟨u,nu,pu⟩ := ih ai
      obtain ⟨v,nv,uv⟩ := h.next nu
      exact ⟨v,nv,h.sumStep pu uv ij⟩
    · have eq : a.val = j := by
        rcases h.tri a.nat (h.nextMem ni ij) with av|eq|ja
        · rcases (ij _).mp av with av'|eq
          · exact (ai (h.transNat ni _ av')).elim
          · exact (ai (eq ▸ .refl _)).elim
        · exact eq
        · exact (h.irreflexive j (aj _ ja)).elim
      exact ⟨z,h.zero,eq ▸ h.sumZero a.nat⟩
  obtain ⟨u,nu,pu⟩ := h.induct P (by fm) init step b.val b.nat ab
  exact ⟨⟨u,nu⟩,ext (h.sumUnique (add a ⟨u,nu⟩) pu)⟩

theorem predecessor (pa : 0 < a) : ∃ b : NN h, b + 1 = a := by
  obtain ⟨i,ni,ia⟩ := (h.pred a.nat).resolve_left (ne_zero pa)
  let b : NN h := ⟨i,ni⟩
  exact ⟨b,(addOne b).trans (ext (h.uniqueSucc b.step ia))⟩

def offer (r a b i j : NN h) := i + j = r ∧ i ≤ a ∧ j ≤ b
def chooseL (T : V) (i j : NN h) := G T i.val j.val
def leftBudget (T : V) (r a b u : NN h) :=
  u = 0 ∨ ∃ i j, offer r a b i j ∧ chooseL T i j ∧ i + u = a
def rightBudget (T : V) (r a b u : NN h) :=
  u = 0 ∨ ∃ i j, offer r a b i j ∧ ¬chooseL T i j ∧ j + u = b

theorem minLeft (T : V) (ex : ∃ i j, offer r a b i j ∧ chooseL T i j) :
    ∃ i j, offer r a b i j ∧ chooseL T i j ∧
      ∀ k l, offer r a b k l → k < i → ¬chooseL T k l := by
  have : Nonempty V := ⟨z⟩
  let P := fun i => ∃ j, N w j ∧ nsum z w i j r.val ∧
    sub i a.val ∧ sub j b.val ∧ G T i j
  have ins (i j : NN h) (o : offer r a b i j) (sel : chooseL T i j) : P i.val := by
    obtain ⟨eq,ia,jb⟩ := o
    exact ⟨j.val,j.nat,eq ▸ add i j,ia,jb,sel⟩
  obtain ⟨i,j,o,sel⟩ := ex
  obtain ⟨k,nk,⟨l,nl,eq,ka,lb,kl⟩,least⟩ :=
    h.subsetLeast P (by fm) ⟨_,i.nat,ins i j o sel⟩
  refine ⟨⟨k,nk⟩,⟨l,nl⟩,⟨ext (h.sumUnique (add _ _) eq),ka,lb⟩,kl,?_⟩
  exact fun u v uv uk sel' => least _ uk (ins u v uv sel')

theorem switchBudget (T : V) (room : r + s < a + b)
    (legal : ∀ i j, offer r a b i j → (chooseL T i j → 0 < i) ∧ (¬chooseL T i j → 0 < j)) :
    ∃ u v, s ≤ u + v ∧ leftBudget T r a b u ∧ rightBudget T r a b v := by
  by_cases ex : ∃ i j, offer r a b i j ∧ chooseL T i j
  · obtain ⟨i,j,o,sel,least⟩ := minLeft T ex
    obtain ⟨u,iu⟩ := gap o.2.1
    have lb : leftBudget T r a b u := .inr ⟨i,j,o,sel,iu⟩
    obtain ⟨k,ki⟩ := predecessor ((legal _ _ o).1 sel)
    have ki' : k < i := by rw [← ki,addOne]; exact nextGt _
    by_cases jb : j < b
    · have jb' : j + 1 ≤ b := by rw [addOne]; exact nextLe jb
      obtain ⟨v,jv⟩ := gap jb'
      have o' : offer r a b k (j+1) :=
        ⟨by rw [← o.1,← ki]; ac_rfl,ki'.le.trans o.2.1,jb'⟩
      refine ⟨u,v,?_,lb,.inr ⟨k,j+1,o',least _ _ o' ki',jv⟩⟩
      have le : r + s + 1 ≤ a + b := by rw [addOne]; exact nextLe room
      have eq : a + b = r + (u+v) + 1 := by rw [← o.1,← iu,← jv]; ac_rfl
      rw [eq,add_le_add_iff_right,add_le_add_iff_left] at le
      exact le
    · have je := le_antisymm o.2.2 (le_of_not_gt jb)
      refine ⟨u,0,?_,lb,.inl rfl⟩
      have eq : a + b = r + u := by rw [← o.1,← iu,← je]; ac_rfl
      rw [eq,add_lt_add_iff_left] at room
      rw [add_zero]
      exact room.le
  · have ar : a < r := by
      by_contra bad
      have o : offer r a b r 0 := ⟨add_zero _,le_of_not_gt bad,nonneg _⟩
      exact (lt_irrefl (0 : NN h)) ((legal _ _ o).2 fun sel => ex ⟨_,_,o,sel⟩)
    obtain ⟨j,aj⟩ := gap ar.le
    have jb : j + s < b := by rw [← aj,add_assoc,add_lt_add_iff_left] at room; exact room
    have o : offer r a b a j :=
      ⟨aj,le_rfl,(le_add_of_nonneg_right (nonneg _)).trans jb.le⟩
    obtain ⟨v,jv⟩ := gap o.2.2
    rw [← jv,add_lt_add_iff_left] at jb
    exact ⟨0,v,by rw [zero_add]; exact jb.le,.inl rfl,
      .inr ⟨a,j,o,fun sel => ex ⟨_,_,o,sel⟩,jv⟩⟩
end NN
end IU842
