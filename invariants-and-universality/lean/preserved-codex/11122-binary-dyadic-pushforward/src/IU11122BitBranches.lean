import IU11122BinaryPrefix

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

/-- Prefix event at a given product point. -/
def Branch (V : ZFCModel.{0}) (x u n e : V.obj) :=
  ∀ v, V.mem v e ↔ V.mem v x ∧ Match2 V v u n

theorem dBranch (V : ZFCModel.{0}) (x u n e : Nat) :
    V.D (fun z => Branch V (z x) (z u) (z n) (z e)) := by
  unfold Branch
  repeat' first | apply dMatch2 | apply D.every | apply D.iff | apply D.atom | apply D.both

def Tail (V : ZFCModel.{0}) (x n : V.obj) (yes : Bool) :=
  ∀ i, V.mem i V.omega → ¬ V.mem i n → (Dig V x i ↔ yes = true)

variable (fair : FairProduct V.toSets V.one j x b μ)
include fair

theorem coord (mi : V.mem i V.omega) : V.mem (V.ordered V.empty i) j :=
  (fair.1 _).mpr ⟨_,_,(one_iff V.laws _).mpr rfl,mi,rfl⟩

theorem dig_iff (mu : V.mem u x) (mi : V.mem i V.omega) :
    Dig V u i ↔ V.app u (V.ordered V.empty i) = V.one := by
  have m := (fair.2.1 _).mp mu
  constructor
  · rintro ⟨_,rfl,h⟩
    exact map_at m h
  intro h
  exact ⟨_,rfl,h ▸ (m.2 _ (coord fair mi)).2⟩

theorem bit_equality (mu : V.mem u x) (mv : V.mem v x) (mi : V.mem i V.omega) :
    (Dig V u i ↔ Dig V v i) ↔ V.app u (V.ordered V.empty i) = V.app v (V.ordered V.empty i) := by
  rw [dig_iff fair mu mi,dig_iff fair mv mi]
  have read (z) (m : V.mem z x) := (two_iff V.laws _).mp (((fair.2.1 _).mp m).2 _ (coord fair mi)).1
  rcases read u mu with h|h <;> rcases read v mv with k|k <;>
    simp only [h,k,tag_neq V,(tag_neq V).symm] <;> tauto

theorem all_bits (mu : V.mem u x) (mv : V.mem v x) (h : Match2 V u v V.omega) : u = v := by
  apply maps_same ((fair.2.1 _).mp mu) ((fair.2.1 _).mp mv)
  intro a ma
  obtain ⟨r,i,mr,mi,rfl⟩ := (fair.1 _).mp ma
  obtain rfl := (one_iff V.laws _).mp mr
  exact (bit_equality fair mu mv mi).mp (h i mi)

theorem splice (mu : V.mem u x) (n : V.obj) (yes : Bool) :
    ∃ v, V.mem v x ∧ Match2 V v u n ∧ Tail V v n yes := by
  let val := if yes then V.one else V.empty
  have mval : V.mem val V.two := by cases yes <;> simp [val,two_iff V.laws]
  have um := (fair.2.1 _).mp mu
  obtain ⟨R,hR⟩ := V.relate j V.two (push n (push u (push val (V.env V.empty)))) (fun z =>
    ∃ i, z 0 = V.ordered (z 5) i ∧ ((V.mem i (z 2) ∧ V.atPair (z 3) (z 0) (z 1)) ∨
      (¬ V.mem i (z 2) ∧ z 1 = z 4))) (by int16410)
  obtain ⟨v,mv,sel⟩ := select hR (by
    intro t mt
    obtain ⟨a,i,ma,_,rfl⟩ := (fair.1 _).mp mt
    obtain rfl := (one_iff V.laws _).mp ma
    by_cases h : V.mem i n
    · exact ⟨_,(um.2 _ mt).1,i,rfl,.inl ⟨h,(um.2 _ mt).2⟩⟩
    exact ⟨_,mval,i,rfl,.inr ⟨h,rfl⟩⟩)
  have vi := (fair.2.1 _).mpr mv
  have key (i) (mi : V.mem i V.omega) :
      (V.mem i n ∧ V.atPair u (V.ordered V.empty i) (V.app v (V.ordered V.empty i))) ∨
      (¬ V.mem i n ∧ V.app v (V.ordered V.empty i) = val) := by
    obtain ⟨k,eq,h⟩ := sel _ (coord fair mi)
    obtain rfl := (ordered_inj (M := V) eq).2
    exact h
  refine ⟨v,vi,?_,?_⟩
  · intro i h
    by_cases mi : V.mem i V.omega
    · exact (bit_equality fair vi mu mi).mpr (map_at um ((key i mi).resolve_right (fun t => t.1 h)).2).symm
    have bad {r : V.obj} (m : V.mem r x) (t : Dig V r i) : False := by
      obtain ⟨_,rfl,e⟩ := t
      obtain ⟨_,_,_,mk,eq⟩ := (fair.1 _).mp (pair_domain ((fair.2.1 _).mp m) e).1
      exact mi ((ordered_inj (M := V) eq).2.symm ▸ mk)
    exact iff_of_false (bad vi) (bad mu)
  intro i mi h
  rw [dig_iff fair vi mi,((key i mi).resolve_left (fun t => h t.1)).2]
  cases yes <;> simp [val,tag_neq V]

theorem branch_fin (mn : V.mem n V.omega) (pr : V.Product V.one n s) :
    FiniteSubset V.toSets s j := by
  refine ⟨?_,finite_prod (1 : N V).finite (finite_num V mn) pr⟩
  intro a ma
  obtain ⟨_,_,mu,mi,rfl⟩ := (pr _).mp ma
  exact (fair.1 _).mpr ⟨_,_,mu,V.omega_ord.1 _ mn _ mi,rfl⟩

theorem branch_cylinder (mu : V.mem u x) (mn : V.mem n V.omega) (pr : V.Product V.one n s) :
    ∃ a, V.Map a s V.two ∧ ∀ e, Branch V x u n e ↔ Cylinder V.toSets x s a e := by
  obtain ⟨a,ma,eq⟩ := restrict_map ((fair.2.1 _).mp mu) (branch_fin fair mn pr).1
  refine ⟨a,ma,fun e => forall_congr' fun v => iff_congr Iff.rfl (and_congr_right fun mv => ?_)⟩
  constructor
  · intro h t mt
    rw [eq _ mt]
    obtain ⟨_,_,mr,mi,rfl⟩ := (pr _).mp mt
    obtain rfl := (one_iff V.laws _).mp mr
    exact (bit_equality fair mv mu (V.omega_ord.1 _ mn _ mi)).mp (h _ mi)
  intro h i mi
  have m := (pr _).mpr ⟨_,_,(one_iff V.laws _).mpr rfl,mi,rfl⟩
  exact (bit_equality fair mv mu (V.omega_ord.1 _ mn _ mi)).mpr ((h _ m).trans (eq _ m))

theorem branch_event (mu : V.mem u x) (mn : V.mem n V.omega) :
    ∃ e, V.mem e b ∧ Branch V x u n e := by
  obtain ⟨s,pr⟩ := V.cartesian V.one n
  obtain ⟨a,ma,h⟩ := branch_cylinder fair mu mn pr
  obtain ⟨e,me,ce,_⟩ := cylinder (V := V) (j := j) (x := x) (b := b)
    ⟨fair.2.1,fair.2.2.1⟩ (branch_fin fair mn pr) ma
  exact ⟨e,me,(h e).mpr ce⟩

end
end IU11122
