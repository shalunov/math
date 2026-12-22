module
public import WeightedNormalizedOrders16
public import WeightedPerturbedFibre16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EAC EACJensen16 EACJensen16.Raw16 EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.Count.HP
def vecClock:ClockPlane ≃ₜ Vec 3 where
  toFun z:=![z.1,z.2.1,z.2.2]
  invFun z:=(z 0,z 1,z 2)
  left_inv z:=rfl
  right_inv z:=by funext i;fin_cases i <;> rfl
  continuous_toFun:=by apply continuous_pi;intro i;fin_cases i <;> first | exact continuous_fst | exact continuous_fst.comp continuous_snd | exact continuous_snd.comp continuous_snd
  continuous_invFun:=(continuous_apply _).prodMk ((continuous_apply _).prodMk (continuous_apply _))
def encHome:Vec 3 ≃ₜ CR 3 where
  toFun:=encode
  invFun:=Phase15.decode (m:=3)
  left_inv:=fun v=>decoded v
  right_inv:=fun v=>encoded_decode v
  continuous_toFun:=encode_cont
  continuous_invFun:=code_cont
def clockCoder:Coder 6:=vecClock.trans encHome
open MvPolynomial
def fixOld {p n b:ℕ}(F:MvPolynomial (Vars p 3 n b) ℂ):Fin 2→MvPolynomial (Vars (p+1) 3 n b) ℂ:=
  ![X (.inr (.inl 0))-X (.inl 0), rename upVar F]
def fiberValue {p n b:ℕ}(f:Vec 3→Vec n)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)(q:Vec p)(t:ℂ)(P:MvPolynomial (Vars p 3 n b) ℂ)(z:Plane):ℂ:=
  value f H c a q (vecClock (t,z)) P
theorem read_up {p n b:ℕ}(f:Vec 3→Vec n)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)(q:Vec p)(t:ℂ)(v:Vec 3)(P:MvPolynomial (Vars p 3 n b) ℂ):
    value f H (Fin.succ∘c) (Fin.succ∘a) (Fin.cons t q) v (rename upVar P)=value f H c a q v P:=by
  unfold value;rw [eval_rename];congr 2
  funext j;rcases j with j|j
  · rfl
  · rcases j with j|j
    · rfl
    · rcases j with j|j
      · rfl
      · simp [upVar,env,Raw16.shift]
theorem read_fixed {p n b:ℕ}(f:Vec 3→Vec n)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)(q:Vec p)(t s:ℂ)(z:ClockPlane)
    (F G:MvPolynomial (Vars p 3 n b) ℂ):
    physical f H (Fin.succ∘(Fin.succ∘c)) (Fin.succ∘(Fin.succ∘a)) (cutBundle (fixOld F) (rename upVar G)) (Fin.cons s (Fin.cons t q)) (vecClock z)
    ↔ z.1=t ∧ fiberValue f H c a q t F z.2=0 ∧ fiberValue f H c a q t G z.2=s:=by
  rw [perturbed]
  have fst:value f H (Fin.succ∘c) (Fin.succ∘a) (Fin.cons t q) (vecClock z) (fixOld F 0)=z.1-t:=by simp [value,fixOld,env];rfl
  have snd:fixOld F 1=rename upVar F:=rfl
  rw [Fin.forall_fin_two,fst,snd,read_up,read_up,sub_eq_zero]
  rcases z with ⟨u,z⟩
  constructor
  · rintro ⟨⟨rfl,old⟩,new⟩;exact ⟨rfl,old,new⟩
  · rintro ⟨rfl,old,new⟩;exact ⟨⟨rfl,old⟩,new⟩
end EAC.ResultI.Weighted15.Divisor16
end
