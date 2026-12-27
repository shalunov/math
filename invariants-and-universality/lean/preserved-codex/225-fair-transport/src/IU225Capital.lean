import IU225Action
import IU863Programs
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Avoid
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {a b c d m n : N M}
def twice (x : N M) := plus x x
def two (M : Model.{u}) : N M := S 1

theorem tw_add (x y z t : N M) :
    plus (plus x y) (plus z t) = plus (plus x z) (plus y t) := by
  rw [IU863.assoc x y,← IU863.assoc y z,comm y z,IU863.assoc z y,← IU863.assoc x z]
theorem monot (h : a ≤ b) (k : c ≤ d) : plus a c ≤ plus b d :=
  ll (monoL c h) (monoR b k)
theorem tmon (h : a ≤ b) : twice a ≤ twice b := monot h h
theorem strict (h : a < b) (k : c ≤ d) : plus a c < plus b d := by
  rw [comm a c,comm b d]
  exact tll (strictR c h) (monoL b k)
theorem power0 : powTwo (M:=M) 0 = 1 := IU863.pow_zero
theorem powerS (i : N M) : powTwo (S i) = twice (powTwo i) := IU863.pow_step i
theorem liftCut (h : a ≤ b) : cut (S b) a = S (cut b a) := by
  rw [cutstep (ltS.mpr h),pred_s]
theorem pay (h : a < b) : twice (powTwo (cut b (S a))) = powTwo (cut b a) := by
  rw [← powerS,show S (cut b (S a)) = cut b a from
    (IU863.rem_grow h (IU863.rem_spec (.inr h))).symm]
theorem strictHalf (b : N M) : powTwo b < twice (powTwo b) := by
  have pos (n : N M) : 0 < powTwo n := by
    apply D.ind (r:=fun n => 0 < powTwo n) _ _ _ n
    · unfold powTwo; fx
    · rw [power0]; exact IU823FO.next 0
    · intro i hi; rw [powerS]; exact tll hi (leP _ _)
  simpa only [p0] using (show plus (powTwo b) 0 < twice (powTwo b) from strictR _ (pos b))

theorem costZ (a l : M.obj) (b : N M) : cost a l b 0 = 0 :=
  iter_zero _ (s:=fun j t => if Has a j then plus t (powTwo (cut b (val M l j))) else t)
    (by intro Γ A i j u v; unfold Has powTwo; fx)
theorem costS (a l : M.obj) (b i : N M) :
    cost a l b (S i) = if Has a i then
      plus (cost a l b i) (powTwo (cut b (val M l i))) else cost a l b i :=
  iter_succ _ (s:=fun j t => if Has a j then plus t (powTwo (cut b (val M l j))) else t)
    (by intro Γ A i j u v; unfold Has powTwo; fx) _

theorem scale (a l : M.obj) (h : ∀ i, i < n → val M l i ≤ b) :
    cost a l (S b) n = twice (cost a l b n) := by
  apply D.ind (r:=fun n => (∀ i, i < n → val M l i ≤ b) →
    cost a l (S b) n = twice (cost a l b n)) _ _ _ n h
  · unfold cost twice Has powTwo; fx
  · intro _; rw [costZ,costZ,twice,p0]
  · intro i ih f
    rw [costS,costS,ih (fun _ u => f _ (trans u (IU823FO.next _))),
      liftCut (f _ (IU823FO.next _)),powerS]
    split
    · exact tw_add _ _ _ _
    · rfl

theorem raiseBudget {a l : M.obj} (h : Budget a l (two M)) (n r : N M) :
    ∃ b, two M ≤ b ∧ r ≤ b ∧ (∀ i, i < n → val M l i ≤ b) ∧
      cost a l b n ≤ powTwo (cut b (two M)) := by
  apply D.ind (r:=fun r => ∃ b, two M ≤ b ∧ r ≤ b ∧
    (∀ i, i < n → val M l i ≤ b) ∧ cost a l b n ≤ powTwo (cut b (two M))) _ _ _ r
  · unfold cost Has powTwo; fx
  · obtain ⟨b,u,v,w⟩ := h n
    exact ⟨b,u,zle _,v,w⟩
  · rintro r ⟨b,u,v,w,k⟩
    refine ⟨S b,ll u (.inr (IU823FO.next _)),monoS v,
      fun i hi => ll (w _ hi) (.inr (IU823FO.next _)),?_⟩
    rw [scale _ _ w,liftCut u,powerS]
    exact tmon k

def length (i : N M) := S (S (S i))
theorem reserve (n : N M) : (∀ i, i < n → length i ≤ S (S n)) :=
  fun _ h => monoS (monoS (Sle.mpr h))

theorem geometric {l : M.obj} (e : ∀ i, val M l i = length i)
    (h : S (S n) ≤ b) : cost M.omega l b n ≤ powTwo (cut b (two M)) := by
  suffices plus (cost M.omega l b n) (powTwo (cut b (S (S n)))) = powTwo (cut b (two M))
    from ll (leP _ _) (.inl this)
  apply D.ind (r:=fun n => S (S n) ≤ b →
    plus (cost M.omega l b n) (powTwo (cut b (S (S n)))) = powTwo (cut b (two M))) _ _ _ n h
  · unfold cost Has powTwo; fx
  · intro _; rw [costZ,zp]; rfl
  · intro i ih hi
    rw [costS,ite_eq_left (show Has M.omega i from i.ok),e,length,IU863.assoc,
      ← show twice (powTwo (cut b (S (S (S i))))) =
        plus (powTwo (cut b (S (S (S i))))) (powTwo (cut b (S (S (S i))))) from rfl,
      pay (Sle.mp hi)]
    exact ih (.inr (Sle.mp hi))
end IU225.Avoid
