import MartinLR.Grid.Miss
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

variable {W : N M → N M → N M}

theorem flip_total (u : Matrix W) (b : N M) :
    Inside (fun w => sigma b (fun i => W i w)) :=
  Matrix.total (f:=fun w i => W i w) (fun i j => u j i) b

theorem word_swap (u : Matrix W) (a n b : N M) :
    sigma b (fun i => totalWords a n (W i)) =
      totalWords a n (fun w => sigma b (fun i => W i w)) := by
  obtain ⟨m,v⟩ := box_card a n
  have z := fnVal M m
  have h : Matrix (fun i j => W i (val M m j)) :=
    fun i j => u i ((FnV.fixed z).call j)
  have v' : Inside (fun w => sigma b (fun i => W i w)) := flip_total u _
  have p : (fun i => totalWords a n (W i)) =
      (fun i => sigma (volume a n) (fun j => W i (val M m j))) :=
    funext fun i => (word_list (u.row _) z v).value
  rw [p,interchange h]
  exact (word_list v' z v).value.symm

theorem word_row (u : Matrix W) (a n : N M) :
    Inside (fun i => totalWords a n (W i)) :=
  graph_exists (Energy.wordsD a (X:=fun z => W (asN M z)) (Num.const _)
    (u (Num.norm (V.root M)).up (Num.norm (V.last _))))

theorem sum_at (u : Inside f) (h : i < n) : f i ≤ sigma n f := by
  have g : Inside (fun j => if i = j then f i else 0) :=
    graph_exists (Num.cond ((Num.const _).eq (Num.norm (V.root M))) (Num.const _) (Num.const _))
  have v : sigma n (fun j => if i = j then f i else 0) = f i := singleton_sum _ _ _ h
  apply ll (Or.inl v.symm)
  apply sigma_mono g u
  intro j _
  split
  · subst j;exact refl _
  exact zle _

theorem word_sum (u : Inside f) (v : Inside g) (a n : N M) :
    totalWords a n (fun w => f w + g w) = totalWords a n f + totalWords a n g :=
  word_add a n u v
theorem word_mul (u : Inside f) (a n c : N M) :
    totalWords a n (fun w => c*f w) = c*totalWords a n f := word_times a n c u
theorem word_fixed (a n c : N M) :
    totalWords a n (fun _ => c) = volume a n*c := word_const _ _ _

def RelD (R : N M → N M → Prop) : Prop :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J : Γ → N M}, Num A I → Num A J →
    D A (fun a => R (I a) (J a))

def Collision (R : N M → N M → Prop) (n w : N M) :=
  ∃ i, i < n ∧ ∃ j, j < i ∧ R (look w j) (look w i)

variable {R : N M → N M → Prop}
theorem collD {I W : Γ → N M} (u : RelD R) (n : Num A I) (w : Num A W) :
    D A (fun z => Collision R (I z) (W z)) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  refine D.exN ((i.lt n.up).and (D.exN ?_))
  exact (j.lt i.up).and (u (w.up.up.look j) (w.up.up.look i.up))

theorem coll_in (u : RelD R) (n : N M) :
    Inside (fun w => bit (M:=M) (Collision R n w)) :=
  graph_exists (bitD (collD u (Num.const _) (Num.norm (V.root M))))

theorem add_atom (u : RelD R)
    (v : ∀ y, y < a → b * sigma a (fun x => bit (R x y)) ≤ a)
    {w : N M} (h : Box n a w) :
    b * sigma a (fun x => bit (Collision R (S n) (consWord n x w))) ≤
      b*a*bit (Collision R n w) + n*a := by
  let r := bit (M:=M) (Collision R n w)
  let J := fun x i => bit (M:=M) (R x (look w i))
  have d : Matrix J := fun x i => bitD (u x ((Num.const _).look i))
  have e : Inside (fun x => bit (M:=M) (Collision R (S n) (consWord n x w))) :=
    graph_exists (bitD (collD u (Num.const _) (consD _ (Num.norm (V.root M)) (Num.const _))))
  have g := sigma_mono (n:=a) e (fnPlus (inside_const r) (d.total n))
  have y : b*sigma n (fun i => sigma a (fun x => J x i)) ≤ n*a := by
    rw [←sum_lmul _ (flip_total d _)]
    exact sum_cap (fnProd (inside_const _) (flip_total d _)) fun i hi => v _ (h.2 i hi)
  have p (x : N M) (_ : x < a) :
      bit (Collision R (S n) (consWord n x w)) ≤ r + sigma n (J x) := by
    by_cases k : Collision R (S n) (consWord n x w)
    · rw [bit_eq k]
      obtain ⟨i,hi,j,hj,l⟩ := k
      rcases casesN i with rfl|⟨i,rfl⟩
      · exact (lt0 _ hj).elim
      have k' := Sle.mp (ltS.mp hi)
      rw [cons_tail _ _ k'] at l
      rcases casesN j with rfl|⟨j,rfl⟩
      · rw [cons_head] at l
        have a' : J x i = 1 := bit_eq l
        exact ll (Or.inl a'.symm) (ll (sum_at (d.row _) k') (leQ _ _))
      have hj' := Sle.mp (ltS.mp hj)
      rw [cons_tail _ _ (tll hj' (le_of_lt k'))] at l
      have a' : r = 1 := bit_eq ⟨i,k',j,hj',l⟩
      exact ll (Or.inl a'.symm) (leP _ _)
    rw [bit_ne k]
    exact zle _
  have p' := mul_lle b (g p)
  rw [sum_add (inside_const r) (d.total _),sum_const,interchange d] at p'
  rw [show b*(a*r+sigma n (fun i => sigma a (fun x => J x i))) =
     b*a*r + b*sigma n (fun i => sigma a (fun x => J x i)) by grind] at p'
  exact ll p' (add_bound (refl _) y)

theorem collision_bound (u : RelD R)
    (v : ∀ y, y < a → b * sigma a (fun x => bit (R x y)) ≤ a) (n : N M) :
    b * totalWords a n (fun w => bit (Collision R n w)) ≤ n*n*volume a n := by
  apply D.ind (r:=fun n => b * totalWords a n (fun w => bit (Collision R n w)) ≤
    n*n*volume a n) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (timesD (Num.const _) (Energy.wordsD a (X:=fun z w => bit (Collision R (asN M z) w))
      i (bitD (collD u i.up (Num.norm (V.last _)))))).le
        (timesD (timesD i i) (volumeD (Num.const _) i))
  · have z : (fun w => bit (M:=M) (Collision R 0 w)) = fun _ => 0 := by
      funext w
      exact bit_ne (fun ⟨i,h,_⟩ => lt0 _ h)
    rw [z,word_const,times_zero,←mul_eq,times_zero]
    exact zle _
  intro n ih
  let J := fun x w => bit (M:=M) (Collision R (S n) (consWord n x w))
  have d : Matrix J := fun x w => bitD (collD u (Num.const _) (consD _ x w))
  have step := word_mono (b:=a) (n:=n)
    (fnProd (inside_const b) (flip_total d a))
    (fnPlus (fnProd (inside_const (b*a)) (coll_in u n)) (inside_const (n*a)))
    (fun _ h => add_atom u v h)
  rw [word_mul (flip_total d _),word_sum (fnProd (inside_const _) (coll_in u n))
    (inside_const _),word_mul (coll_in u _),word_fixed] at step
  rw [words_step (coll_in u _),word_swap d]
  apply ll step
  let C := totalWords a n (fun w => bit (Collision R n w))
  change b*a*C + volume a n*(n*a) ≤ S n*S n*volume a (S n)
  rw [show b*a*C = a*(b*C) by grind,volS,succ_add]
  apply ll (add_bound (mul_lle a ih) (refl _))
  exact slack ((n+1)*a*volume a n) (by grind)

end MartinLR.Grid
