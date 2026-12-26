import IUBadForestLabels
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A largest-level edge in any trail is uniquely determined by the
common tail of the vertices above that level. The endpoints of the trail
therefore differ at that bit. -/
namespace IUA11.Shift
open Game Set SimpleGraph
open scoped Classical
noncomputable section

def H : SimpleGraph X where
  Adj x y := ∃ i, Along i x y
  symm := by constructor; rintro x y ⟨i,h⟩; exact ⟨i,h.symm⟩
  loopless := by constructor; rintro x ⟨_,h⟩; exact h.ne rfl

def level (e : Sym2 X) :=
  if h : ∃ n, ∃ x, s(x,toggle n x) = e then h.choose else 0

theorem level_pair (x : X) (n : ℕ) : level s(x,toggle n x) = n := by
  have h : ∃ m, ∃ z, s(z,toggle m z) = s(x,toggle n x) := ⟨n,x,rfl⟩
  rw [level,dite_eq_left h]
  obtain ⟨z,hz⟩ := h.choose_spec
  rcases Sym2.eq_iff.mp hz with ⟨rfl,e⟩ | ⟨rfl,e⟩
  · exact toggle_inj _ e
  · exact toggle_inj _ (e.trans (toggle_twice n x).symm)

def topEdge (n : ℕ) (x : X) : Sym2 X :=
  let z : X := fun j => if j < n then seed n j else if j = n then false else x j
  s(z,toggle n z)

theorem edge_above {m n : ℕ} (hm : m ≤ n) (x : X) :
    topEdge n (toggle m x) = topEdge n x := by
  have e : (fun j => if j < n then seed n j else if j = n then false else toggle m x j) =
      (fun j => if j < n then seed n j else if j = n then false else x j) := by
    funext j
    split
    · rfl
    split
    · rfl
    exact toggle_other (by omega) _
  unfold topEdge
  rw [e]

theorem edge_at {n : ℕ} {x : X} (h : x ∈ PiNat.cylinder (seed n) n) :
    s(x,toggle n x) = topEdge n x := by
  let z : X := fun j => if j < n then seed n j else if j = n then false else x j
  have hother (j : ℕ) (hj : j ≠ n) : z j = x j := by
    dsimp [z]
    split
    next hlt => exact (PiNat.mem_cylinder_iff.mp h _ hlt).symm
    rfl
  change _ = s(z,toggle n z)
  cases hx : x n with
  | false =>
    have hz : z = x := by
      funext j
      by_cases he : j = n
      · simp [he,z,hx]
      exact hother j he
    rw [hz]
  | true =>
    have hz : z = toggle n x := by
      funext j
      by_cases he : j = n
      · simp [he,z,hx,toggle]
      exact (hother j he).trans (toggle_other he x).symm
    rw [hz,toggle_twice]
    exact Sym2.eq_swap

theorem trail_level {x y : X} (p : H.Walk x y) (ht : p.IsTrail) (n : ℕ)
    (bd : ∀ e ∈ p.edges, level e ≤ n) :
    (∀ e ∈ p.edges, level e = n → e = topEdge n x) ∧
    ((∃ e ∈ p.edges, level e = n) ↔ x n ≠ y n) := by
  induction p with
  | nil => simp
  | @cons x u y h q ih =>
    obtain ⟨i,m,⟨_,hr⟩,eq⟩ := show ∃ i, Along i x u from h
    subst u
    rw [Walk.edges_cons] at bd ⊢
    have hm := bd s(x,toggle m x) (List.mem_cons_self)
    rw [level_pair] at hm
    obtain ⟨he,hd⟩ := ih ht.of_cons (fun _ hk => bd _ (List.mem_cons_of_mem _ hk))
    rw [edge_above hm] at he
    constructor
    · intro e hk hn
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [level_pair] at hn
        subst n
        exact edge_at hr
      exact he e hk hn
    · simp only [List.mem_cons,or_and_right,exists_or,
        exists_eq_left,level_pair,hd]
      rcases hm.eq_or_lt with rfl | hl
      · have hno : ¬∃ e ∈ q.edges, level e = m := by
          rintro ⟨e,hk,hn⟩
          have hnmem : s(x,toggle m x) ∉ q.edges := (List.nodup_cons.mp ((Walk.isTrail_def _).mp ht)).1
          exact hnmem (by rw [edge_at hr,← he e hk hn]; exact hk)
        have ee := not_ne_iff.mp (mt hd.mpr hno)
        rw [← ee]
        exact iff_of_true (.inl rfl) (toggle_apply _ _).symm
      simp [hl.ne,toggle_other hl.ne']

theorem H_acyclic : H.IsAcyclic := by
  intro x p hp
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil p.edges fun h => hp.not_nil (Walk.edges_eq_nil.mp h)
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image p.edges.toFinset level
    ⟨e,List.mem_toFinset.mpr he⟩
  exact ((trail_level p hp.isTrail _ (fun e h => hmax e (List.mem_toFinset.mpr h))).2.mp
    ⟨k,List.mem_toFinset.mp hk,rfl⟩) rfl

end
end IUA11.Shift
