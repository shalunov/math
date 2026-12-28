import IU11121RowsMapSuccessor
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N

theorem empty_functions (fn : FunctionBox V V.empty a X) : X = V.singleton V.empty := by
  apply V.laws.ext
  intro f
  rw [fn,Forcing.singleton_iff V.laws]
  constructor
  · intro m
    exact empty_bound (V:=V) fun _ k => by
      obtain ⟨i,h,_⟩ := m.1 _ k
      exact (V.laws.empty_spec _ h).elim
  rintro rfl
  exact ⟨fun _ k => (V.laws.empty_spec _ k).elim,fun _ k => (V.laws.empty_spec _ k).elim⟩

theorem function_finite (ha : FiniteSet V a) (hn : V.mem n V.omega) (fn : FunctionBox V n a X) :
    FiniteSet V X := by
  have solve : ∀ i, V.mem i V.omega → ∀ t, FunctionBox V i a t → FiniteSet V t := by
    apply V.induct (push a (V.env V.omega)) (fun z => ∀ t, FunctionBox V (z 0) (z 1) t →
      ∃ m, V.mem m (z 2) ∧ V.Equinum t m) (by unfold FunctionBox;sets16410)
    · intro t ht
      change FiniteSet V t
      change FunctionBox V V.empty a t at ht
      rw [empty_functions ht]
      exact fin_single V _
    intro i _ ih t ht
    change ∀ s, FunctionBox V i a s → FiniteSet V s at ih
    change FunctionBox V (V.succ i) a t at ht
    obtain ⟨s,hs⟩ := V.map_space i a
    obtain ⟨p,hp⟩ := V.cartesian s a
    exact finite_of_bound (small_of_equinum (tail_bijection hs ht hp))
      (finite_prod (ih _ hs) ha hp)
  exact solve _ hn _ fn

def internalExp (a b : Iℕ V) : Iℕ V := number V (V.map_space b.val a.val).choose

theorem exp_count (fn : FunctionBox V α.val β.val X) : number V X = internalExp β α := by
  unfold internalExp
  have h := (V.map_space α.val β.val).choose_spec
  rw [V.laws.ext X _ fun f => (fn f).trans (h _).symm]

theorem exp_zero (a : Iℕ V) : internalExp a 0 = 1 := by
  obtain ⟨X,hX⟩ := V.map_space V.empty a.val
  rw [← exp_count (α:=0) (β:=a) hX,empty_functions hX,singleton_count]

theorem exp_next (a n : Iℕ V) : internalExp a (n + 1) = internalExp a n * a := by
  obtain ⟨X,hX⟩ := V.map_space n.val a.val
  obtain ⟨Y,hY⟩ := V.map_space (n+1).val a.val
  obtain ⟨P,hP⟩ := V.cartesian X a.val
  have fx := function_finite a.finite n.num hX
  have fy := function_finite a.finite (n+1).num hY
  have eq : V.Equinum Y P := tail_bijection hX (by rw [← next_val];exact hY) hP
  have k := (number_eq fy (finite_prod fx a.finite hP)).mp eq
  rwa [exp_count (α:=n+1) (β:=a) hY,prod_count fx a.finite hP,
    exp_count (α:=n) (β:=a) hX,number_val] at k

theorem power_read : powerNat V.toSets α.val β.val x ↔ x = (internalExp α β).val := by
  constructor
  · rintro ⟨_,_,mx,Y,hY,eq⟩
    have fx := function_finite α.finite β.num hY
    exact (count_eq_num fx mx eq).symm.trans (congrArg ProductSpace.N.val
      (exp_count (α:=β) (β:=α) hY))
  rintro rfl
  obtain ⟨Y,hY⟩ := V.map_space β.val α.val
  refine ⟨α.num,β.num,(internalExp α β).num,Y,hY,?_⟩
  exact (number_eq (function_finite α.finite β.num hY) (internalExp α β).finite).mpr
    ((exp_count (α:=β) (β:=α) hY).trans (number_val _).symm)

end
end IU11121.Spectra.FreshRows
