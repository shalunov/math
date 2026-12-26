import IU641Convergence

/-! Invariants and Universality, Theorem 6.4.1 (Chan–Meehan Question 20.3).
All fixed graphs precede the quantifier over full internal subsets. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open TailLift
namespace Trio
variable {F X Y : M.obj} {p q k l a b i j r d n : N M} {x y z : M.obj}
variable {W P : M.obj}

variable {B D : M.obj}

theorem distinct (w : Legal M W) (mem : ∀ i, M.mem (arr M X i) (grid M))
    (occ : ∀ n, ∃ r d, n ≤ r ∧ Band M D n d ∧ Record M X (val M W n) r d)
    (hi : i < threeN M) (hj : j < threeN M) (e : tag M X i = tag M X j) : i = j := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,h⟩ := (cls1_eq (mem j)).mp e
  have absent (n : N M) (l : k ≤ n) : val M W n ≠ i ∧ val M W n ≠ j := by
    obtain ⟨r,d,a,_,v⟩ := occ n
    have eq (m : N M) : digit M (arr M X i) r m ↔ digit M (arr M X j) r m := by
      rw [digit,digit,h r (ll l a)]
    constructor
    · intro u; rw [u] at v; exact (v.2 j hj (Ne.symm ne)).2 (eq _)
    · intro u; rw [u] at v; exact (v.2 i hi ne).2 (eq _).symm
  obtain ⟨a,b⟩ := absent k (refl _)
  obtain ⟨c,d⟩ := absent (S k) (le_of_lt (next _))
  exact two_of_three hi hj (w.1 k) (w.1 _) ne (w.2 k) a b c d

theorem realize (red : Reduction1 M F)
    (target : ∀ x, M.mem x (grid M) → M.mem (cls1 M (read M F x)) B) (z : M.obj) :
    ∃ T, Three M B T ∧ Encoded M T z := by
  obtain ⟨W,w,s⟩ := spell M z
  obtain ⟨P,h⟩ := path_exists red w
  obtain ⟨X,t⟩ := limits (M:=M) F P
  obtain ⟨D,u,occ,label⟩ := h.word red t
  have mem (i) : M.mem (arr M X i) (grid M) := by rw [t]; exact red.1.2 _ (limit_grid _ _)
  have good (i) : M.mem (tag M X i) B := by rw [tag,t]; exact target _ (limit_grid _ _)
  have inj (i j : N M) (hi : i < threeN M) (hj : j < threeN M) :=
    distinct w mem occ hi hj
  obtain ⟨a,b,c⟩ := small3 M
  let T := triple M (tag M X 0) (tag M X (S 0)) (tag M X (S (S 0)))
  have ht : Three M B T := ⟨_,_,_,good 0,good (S 0),good (S (S 0)),
    fun v => sn _ (inj _ _ a b v).symm,fun v => sn _ (inj _ _ a c v).symm,
    fun v => ne_of_lt (next _) (inj _ _ b c v),rfl⟩
  have list : ListOf M X T := by
    refine ⟨fun i _ => mem i,inj,?_⟩
    intro q
    unfold T
    rw [triple_mem]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨_,a,rfl⟩
      · exact ⟨_,b,rfl⟩
      · exact ⟨_,c,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      rcases cases3 hi with rfl|rfl|rfl <;> simp
  obtain ⟨G,v⟩ := seq_exists (x:=fun n => tag M X (val M W n))
    (cls1V ((V.const X).rd (by fo)))
  have ge (n : N M) : arr M G n = tag M X (val M W n) := seq_read v n
  have letters (i j : N M) : arr M G i = arr M G j ↔ val M W i = val M W j := by
    rw [ge,ge]
    exact ⟨inj _ _ (w.1 _) (w.1 _),congrArg (tag M X)⟩
  refine ⟨T,ht,X,D,G,list,⟨u,?_,?_,?_⟩,?_⟩
  · exact fun n g => w.2 _ ((letters _ _).mp g)
  · intro n
    obtain ⟨r,d,l,y,k⟩ := occ n
    exact ⟨r,d,l,y,_,k,ge n⟩
  · rintro n r d q l ⟨i,g,rfl⟩
    rw [label n i r d l g,ge]
  · exact fun n => (s n).trans (not_congr (letters _ _).symm)

end Trio

theorem x1_CM203 (ad : AD M) : ∃ J, FixedJ M (X1 M) J := by
  obtain ⟨J,g,u⟩ := compressed_graph M
  refine ⟨J,g,?_⟩
  intro B h
  obtain ⟨F,r,t⟩ := TailLift.continuous_copy ad h
  exact u _ h.1 fun z _ => Trio.realize r t z

end IU641.FO

namespace IU641
universe u

/-- The complete printed theorem, in the arbitrary pure membership ZF model. -/
theorem printed_CM203_arity_6_4_1 (M : IU823FO.Model.{u}) (ad : IU823FO.AD M) :
    IU641.FO.CM203 M :=
  ⟨FO.x1_CM203 ad,FO.x3_CM203 ad⟩

theorem ordered_CM203_arity_6_4_1 (M : IU823FO.Model.{u}) (ad : IU823FO.AD M) :
    (∃ F, FO.OrderedWitness M (FO.X1 M) F) ∧ (∃ F, FO.OrderedWitness M (FO.X3 M) F) := by
  obtain ⟨⟨_,h⟩,_,_,_,a⟩ := printed_CM203_arity_6_4_1 M ad
  exact ⟨FO.order_witness h,a.1⟩

end IU641
