import IU823WordsFO
namespace IU872.ZF.To823
open IU823FO Classical
noncomputable section
universe u
variable {M : Model.{u}} {o f g : Fn M}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

theorem least_zero (h : Inside f) (n : N M) (eq : f n = 0) :
    ∃ i, f i = 0 ∧ ∀ j, j < i → f j ≠ 0 := by
  obtain ⟨s,rfl⟩ := h.repr
  have aux (m : N M) : (∃ i, i < m ∧ val M s i = 0) →
      ∃ i, i < m ∧ val M s i = 0 ∧ ∀ j, j < i → val M s j ≠ 0 := by
    apply D.ind (r:=fun m => (∃ i, i < m ∧ val M s i = 0) →
      ∃ i, i < m ∧ val M s i = 0 ∧ ∀ j, j < i → val M s j ≠ 0)
      _ (by rintro ⟨i,t,_⟩; exact (lt0 _ t).elim) _ m
    · fw
    rintro k ih ⟨i,d,u⟩
    by_cases e : ∃ j, j < k ∧ val M s j = 0
    · obtain ⟨a,b,c⟩ := ih e
      exact ⟨a,ltS.mpr (.inr b),c⟩
    · have w := (ltS.mp d).resolve_right (fun v => e ⟨i,v,u⟩)
      subst i
      exact ⟨k,next _,u,fun j l t => e ⟨j,l,t⟩⟩
  obtain ⟨i,_,a⟩ := aux (S n) ⟨n,next _,eq⟩
  exact ⟨i,a⟩

def firstZero (f : Fn M) := pick 0 (fun i => f i = 0 ∧ ∀ j, j < i → f j ≠ 0)

theorem firstZero_spec (h : Inside f) {n : N M} (eq : f n = 0) :
    f (firstZero f) = 0 ∧ ∀ j, j < firstZero f → f j ≠ 0 := by
  obtain ⟨i,a,u⟩ := least_zero h n eq
  have e : firstZero f = i := by
    unfold firstZero
    refine pick_spec ⟨a,u⟩ ?_
    rintro j ⟨b,v⟩
    exact anti ((total j i).resolve_right (fun t => v i t a))
      ((total i j).resolve_right (fun t => u j t b))
  rw [e]
  exact ⟨a,u⟩

theorem finite_cert (h : Inside f) (x n : N M)
    (e : ∀ i, i < n → ∃ w, f (cp (cp x i) w) = 0) :
    ∃ t, ∀ i, i < n → f (cp (cp x i) (look t i)) = 0 := by
  let a := fun i => firstZero (fun j => f (cp (cp x i) j))
  have k : Inside a := by
    obtain ⟨s,r⟩ := h.repr
    unfold a firstZero
    rw [r]
    apply graph_exists
    apply IU823FO.Num.pick
    fw
  refine ⟨tab n a,fun i hi => ?_⟩
  rw [look_tab k hi]
  have l : Inside (fun j => f (cp (cp x i) j)) := by
    obtain ⟨s,r⟩ := h.repr
    rw [r]
    apply graph_exists
    fw
  obtain ⟨w,p⟩ := e i hi
  exact (firstZero_spec l (n:=w) p).1

def checkAll (f : Fn M) (n : N M) := iter 0 (fun i k => if k = 0 then f i else 1) n

theorem checkAll_zero (h : Inside f) (n : N M) :
    checkAll f n = 0 ↔ ∀ j, j < n → f j = 0 := by
  obtain ⟨s,rfl⟩ := h.repr
  have step : Step (M:=M) (fun i k => if k = 0 then val M s i else 1) := by
    intro Γ A i j hi hj
    fw
  unfold checkAll
  apply D.ind (r:=fun n => iter 0 (fun i k => if k = 0 then val M s i else 1) n = 0 ↔
      ∀ j, j < n → val M s j = 0) _ _ _ n
  · fw
  · rw [iter_zero _ step]
    exact ⟨fun _ j lt => (lt0 _ lt).elim,fun _ => rfl⟩
  · intro i ih
    rw [iter_succ _ step]
    by_cases e : ∀ j, j < i → val M s j = 0
    · rw [ite_eq_left (ih.mpr e)]
      exact ⟨fun t j h => (ltS.mp h).elim (fun u => u.symm ▸ t) (e j),fun t => t i (next _)⟩
    · rw [ite_eq_right (fun t => e (ih.mp t))]
      exact ⟨fun t => (nz t).elim,fun t => (e fun j a => t j (ltS.mpr (.inr a))).elim⟩
end
end IU872.ZF.To823
