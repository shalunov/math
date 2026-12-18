module

public import Paper3.CutGraph
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {k m : ℕ}
def ball (x : Spin n) (R : ℕ) := univ.filter (fun y => d x y ≤ R)
def deg (A : Spin n → Prop) (x : Spin n) := #{y | conflict A x y}
theorem degree (A : Spin n → Prop) (x : Spin n) : deg A x ≤ n+n.choose 2 := by
  let e (y : Spin n) := univ.filter (fun i => x i ≠ y i)
  have hi : Function.Injective e := by
    intro y z he
    funext i
    have h : i ∈ e y ↔ i ∈ e z := he ▸ Iff.rfl
    simp only [e,mem_filter,mem_univ,true_and] at h
    generalize x i = u at h
    generalize y i = v at *
    generalize z i = w at *
    cases u <;> cases v <;> cases w <;> simp_all
  let s := (univ : Finset (Fin n))
  refine le_trans (b:=#(powersetCard 1 s ∪ powersetCard 2 s))
    (card_le_card_of_injOn e ?_ hi.injOn) ?_
  · intro y hy
    have hh := (mem_filter.mp hy).2
    have hn : d x y ≠ 0 := fun h => hh.2.2.1 (d_zero h)
    have hu := hh.2.2.2
    have he : #(e y) = d x y := rfl
    simp only [SetLike.mem_coe,mem_union,mem_powersetCard]
    exact or_iff_not_imp_left.mpr fun h => ⟨subset_univ _,by
      have : #(e y) ≠ 1 := fun h' => h ⟨subset_univ _,h'⟩
      omega⟩
  exact (card_union_le _ _).trans_eq (by simp [s])

theorem translate (x y : Spin n) : d (fun _ => false) (shift x y) = d x y := by
  unfold High.dist
  congr 1
  ext i
  unfold shift
  cases x i <;> cases y i <;> simp

theorem ball_card (x : Spin n) (R : ℕ) : #(ball x R) = #(ball (fun _ : Fin n => false) R) := by
  apply card_bij (fun y _ => shift x y)
  · intro y h
    exact mem_filter.mpr ⟨mem_univ _,by rw [translate]; exact (mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => (move x).injective h
  intro z hz
  obtain ⟨y,rfl⟩ := (move x).surjective z
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,by
    have h : d (fun _ => false) (shift x y) ≤ R := (mem_filter.mp hz).2
    rwa [translate] at h⟩,rfl⟩

def candidates (n k m : ℕ) := univ.filter fun f : Fin (k+1) → Spin n =>
  (∀ i, d (f 0) (f i) ≤ k*m+1) ∧
  ∀ i j, i ≠ j → m-1 ≤ d (f i) (f j) ∧ d (f i) (f j) ≤ 2*(k+1)*m

theorem candidate_count (x : Spin n) (k m : ℕ) :
    #(candidates n k m) ≤ 2^n * #(ball x (k*m+1))^k := by
  let B := ball (fun _ : Fin n => false) (k*m+1)
  let E (f : ↥(candidates n k m)) : Spin n × (Fin k → ↥B) :=
    (f.val 0,fun i => ⟨shift (f.val 0) (f.val i.succ),mem_filter.mpr ⟨mem_univ _,by
      rw [translate]; exact (mem_filter.mp f.property).2.1 _⟩⟩)
  have hi : Function.Injective E := by
    intro f g h
    apply Subtype.ext
    have he : f.val 0 = g.val 0 := congrArg Prod.fst h
    funext i
    refine Fin.cases he (fun j => ?_) i
    have hh : shift (f.val 0) (f.val j.succ) = shift (g.val 0) (g.val j.succ) :=
      congrArg (fun q => (q.2 j).val) h
    rw [he] at hh
    exact (move (g.val 0)).injective hh
  have hh := Fintype.card_le_of_injective E hi
  rw [ball_card x]
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,B] using hh

theorem selected {g : Couplings n p} (hm : 2 ≤ m)
    (h : ¬narrow (high g t) (k*m)) :
    ∃ f ∈ candidates n k m, (∀ i, high g t (f i)) ∧ Function.Injective f := by
  unfold narrow at h
  push Not at h
  obtain ⟨x,y,⟨L,w,rfl,rfl,ha,hs⟩,he⟩ := h
  obtain ⟨j,hj,hz,hd⟩ := crossings n p (k+1) m t g L w (by omega) hm ha hs he
  let f := fun i => w (j i)
  have hu (i l : Fin (k+1)) (h : i < l) :
      m-1 ≤ d (f i) (f l) ∧ d (f i) (f l) ≤ 2*(k+1)*m := by
    have hh := Nat.mul_le_mul_right m (show 1 ≤ l.val-i.val by omega)
    rw [one_mul] at hh
    exact ⟨(Nat.sub_le_sub_right hh 1).trans (hd i l h).2.1,(hd i l h).2.2⟩
  have hv (i l : Fin (k+1)) (h : i ≠ l) :
      m-1 ≤ d (f i) (f l) ∧ d (f i) (f l) ≤ 2*(k+1)*m := by
    rcases lt_or_gt_of_ne h with h|h
    · exact hu i l h
    rw [d_sym]; exact hu l i h
  refine ⟨f,mem_filter.mpr ⟨mem_univ _,?_,hv⟩,fun i => (hj i).2.1,?_⟩
  · intro i
    unfold f
    rw [hz 0 rfl]
    exact (hj i).2.2.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right m (by omega)) _)
  intro i l hel
  by_contra h
  have hh := (hv i l h).1
  rw [hel,d_self] at hh
  omega
end Paper3.Cut
