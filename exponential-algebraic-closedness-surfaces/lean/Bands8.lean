module
public import Rank8
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local

variable {m n : ℕ} {S : Set (Space n)} {g h : Space n → ℝ} {α ι : Type}

def tail (x : Space (n+1)) : Space n := fun i => x i.succ
def blend (a b t : ℝ) := a + t * (b - a)
def between (a b s : ℝ) := ∃ t ∈ Ioo (0:ℝ) 1, blend a b t = s

theorem between_same (a : ℝ) : between a a a :=
  ⟨1/2,by norm_num,by simp [blend]⟩

theorem between_iff {a b s : ℝ} (hab : a < b) :
    between a b s ↔ s ∈ Ioo a b := by
  have h := sub_pos.mpr hab
  constructor
  · rintro ⟨t,⟨ht,ht'⟩,rfl⟩
    unfold blend
    exact ⟨lt_add_of_pos_right _ (mul_pos ht h),by nlinarith⟩
  rintro ⟨ha,hb⟩
  exact ⟨(s-a)/(b-a),⟨div_pos (sub_pos.mpr ha) h,(div_lt_one h).mpr (by linarith)⟩,
    by rw [blend,div_mul_cancel₀ _ h.ne']; ring⟩

def band (g h : Space n → ℝ) (S : Set (Space n)) : Set (Space (n+1)) :=
  {y | tail y ∈ S ∧ between (g (tail y)) (h (tail y)) (y 0)}

theorem unput (t : ℝ) (x : Space n) : tail (put t x) = x := by
  funext i; simp [tail,put]

theorem first_put (t : ℝ) (x : Space n) : put t x 0 = t := by simp [put]

theorem band_at {t : ℝ} {x : Space n} :
    put t x ∈ band g h S ↔ x ∈ S ∧ between (g x) (h x) t := by
  simp only [band,mem_ofPred_eq,unput,first_put]

def Layer (Y : Set (Space (n+1))) :=
  ∃ (S : Set (Space n)) (g h : Space n → ℝ),
    Def S ∧ Graph S g ∧ Graph S h ∧ ContinuousOn g S ∧ ContinuousOn h S ∧ Y = band g h S

theorem split_band (u : Unary) (hs : Def S) (hg : Graph S g) (hh : Graph S h) :
    Pieces Layer (band g h S) := by
  apply (both_cont u hs hg hh).substitute (band g h)
  · ext; simp [band]
  · intro A B
    ext; simp [band,or_and_right]
  exact fun T ht hc => .one ⟨T,g,h,hc.1,restrict_graph hg hc.1 ht,
    restrict_graph hh hc.1 ht,hc.2.1,hc.2.2,rfl⟩

theorem pieces_family {Q : Set α → Prop} (a : Finset ι) (F : ι → Set α)
    (hf : ∀ i, Pieces Q (F i)) : Pieces Q {x | ∃ i ∈ a, x ∈ F i} := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    rw [show {x | ∃ i ∈ (∅ : Finset ι), x ∈ F i} = ∅ by ext; simp]
    exact .nil
  | @insert i s _ ih =>
    rw [show {x | ∃ j ∈ insert i s, x ∈ F j} = F i ∪ {x | ∃ j ∈ s, x ∈ F j} by
      ext; simp]
    exact .join (hf i) ih

theorem split_last (u : Unary) {Y : Set (Space (n+1))} (hy : Def Y)
    (hb : ∀ y ∈ Y, y 0 ∈ Ioo (0:ℝ) 1) : Pieces Layer Y := by
  let P := fun (x : Space n) (t : ℝ) => put t x ∈ Y
  have hp : Binary P := binary_put hy
  obtain ⟨K,hK⟩ := edge_size u hp
  obtain ⟨A,hA⟩ := enumerate (P := edge P) (edge_binary hp) (edge_finite u hp) hK
  let G := fun (i : Branch n × Branch n) => band i.1.f i.2.f (accepted P i.1 i.2)
  have he : Y = {y | ∃ i ∈ A ×ˢ A, y ∈ G i} := by
    ext y
    have hyt : put (y 0) (tail y) = y := Fin.cons_self_tail y
    constructor
    · intro h
      have h' : P (tail y) (y 0) := by unfold P; rwa [hyt]
      rcases edge_or_gap u hp _ _ (hb y h) h' with ht|⟨a,b,ha,hb,ht,hi⟩
      · obtain ⟨i,hi,hx,hei⟩ := (hA _ _).mp ht
        refine ⟨(i,i),Finset.mem_product.mpr ⟨hi,hi⟩,⟨hx,hx,Or.inl ⟨rfl,?_⟩⟩,?_⟩
        · rwa [hei]
        change between (i.f (tail y)) (i.f (tail y)) (y 0)
        rw [hei]
        exact between_same _
      obtain ⟨i,hi',hx,rfl⟩ := (hA _ _).mp ha
      obtain ⟨j,hj,hy',rfl⟩ := (hA _ _).mp hb
      have hij := ht.1.trans ht.2
      exact ⟨(i,j),Finset.mem_product.mpr ⟨hi',hj⟩,
        ⟨hx,hy',Or.inr ⟨hij,hi⟩⟩,(between_iff hij).mpr ht⟩
    rintro ⟨⟨i,j⟩,_,⟨_,_,ha⟩,ht⟩
    suffices P (tail y) (y 0) by unfold P at this; rwa [hyt] at this
    change Allow P (tail y) (i.f (tail y)) (j.f (tail y)) at ha
    change between (i.f (tail y)) (j.f (tail y)) (y 0) at ht
    rcases ha with ⟨he,hp'⟩|⟨hlt,hh⟩
    · obtain ⟨t,_,e⟩ := ht
      simp only [blend,← he,sub_self,mul_zero,add_zero] at e
      rwa [e] at hp'
    exact hh _ ((between_iff hlt).mp ht)
  rw [he]
  apply pieces_family _ G
  intro i
  have ht := accepted_def hp i.1 i.2
  exact split_band u ht (restrict_graph i.1.graph ht fun _ h => h.1)
    (restrict_graph i.2.graph ht fun _ h => h.2.1)

end EAC.ResultI.Count.HP.Local
end
