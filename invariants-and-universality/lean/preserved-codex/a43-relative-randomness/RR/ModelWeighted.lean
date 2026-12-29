import RR.ModelBoundary

/-! Exact dyadic accumulation in the model's arithmetic. After n steps
the numerator is 4^n times the sum of entries j<n with weights
2^(-2j-1). The estimates use internal induction on coded tables. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Radius
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 2300000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {f g a b o : Fn M} {n m p q B : N M}

def four (x : N M) := ev (ev x)
def addDigit (f : Fn M) (j x : N M) := plus (four x) (ev (f j))
def part (f : Fn M) (n : N M) := iter 0 (addDigit f) n

theorem step (h : Inside f) : Step (addDigit f) := by
  intro Γ A i j u v
  have t := (FnV.fixed h).call u
  exact ((v.add v).add (v.add v)).add (t.add t)

theorem partD (h : Inside f) (v : Num A i) : Num A (fun z => part f (i z)) :=
  Num.iter (s:=fun _ => addDigit f) (Num.const _) v
    (step h (Num.norm (V.last _)).up (Num.norm (V.last _)))

theorem partPC {s : N M → Fn M} (u : Computes o a)
    (v : Computes o (fun i => s (lo i) (hi i))) :
    Computes o (fun i => part (s i) (a i)) := by
  have y := ident (M:=M) (o:=o) |>.right.right
  have z := (v.ap (ident.left.pair ident.right.left)).cong (b:=fun i => s (lo i) (lo (hi i)))
    fun _ => by simp only [lo_cp,hi_cp]
  exact loop (s:=fun i => addDigit (s i)) u (kon 0)
    (((y.add y).add (y.add y)).add (z.add z))

theorem part_zero (h : Inside f) : part f 0 = 0 := iter_zero _ (step h)
theorem part_s (h : Inside f) (n : N M) : part f (S n) = plus (four (part f n)) (ev (f n)) :=
  iter_succ _ (step h) _

theorem double_le (h : n ≤ m) : ev n ≤ ev m := sum_mono h h
theorem four_le (h : n ≤ m) : four n ≤ four m := double_le (double_le h)
theorem double_add (a b : N M) : ev (plus a b) = plus (ev a) (ev b) := add_swap a b a b
theorem four_add (a b : N M) : four (plus a b) = plus (four a) (four b) := by
  rw [four,double_add,double_add]; rfl
theorem shift_four (x n : N M) : stretch (four x) n = four (stretch x n) := by
  simp only [four,ev,stretch_add]
theorem shift_pair (x k : N M) :
    stretch x (ev (S k)) = four (stretch x (ev k)) := by
  rw [evS,stretch_s,stretch_s]; rfl

theorem room (h : n ≤ B) (x : N M) :
    plus (plus (four x) (ev n)) B ≤ four (plus x B) := by
  rw [four_add,add_assoc]
  exact monoR _ (sum_mono (double_le h) (leP B B))

theorem part_scaled (h : Inside f) (k n : N M) :
    stretch (part f n) k = part (fun i => stretch (f i) k) n := by
  have g : Inside (fun i => stretch (f i) k) :=
    graph_exists (stretchD ((FnV.fixed h).call (Num.norm (V.root M))) (Num.const _))
  apply D.ind (r:=fun t => stretch (part f t) k = part (fun i => stretch (f i) k) t) _ _ _ n
  · let t := Num.norm (V.root M)
    exact (stretchD (partD h t) (Num.const _)).eq (partD g t)
  · rw [part_zero h,part_zero g,zero_stretch]
  intro i ih
  rw [part_s h,part_s g,stretch_add,shift_four,ih,ev,stretch_add]
  rfl

theorem part_compare (h : Inside f) (g' : Inside g)
    (u : ∀ i, i < n → f i ≤ plus (g i) B) :
    plus (part f n) B ≤ plus (part g n) (stretch B (ev n)) := by
  apply D.ind (r:=fun t => t ≤ n → plus (part f t) B ≤ plus (part g t) (stretch B (ev t)))
    _ _ _ n (refl _)
  · let t := Num.norm (V.root M)
    exact (t.le (Num.const _)).imp (((partD h t).add (Num.const _)).le
      ((partD g' t).add (stretchD (Num.const _) (t.add t))))
  · intro _
    rw [part_zero h,part_zero g',ev0,stretch_zero]
    exact refl _
  intro i ih l
  rw [part_s h,part_s g',shift_pair]
  apply ll (monoL _ (monoR _ (double_le (u i (Sle.mp l)))))
  rw [double_add,← add_assoc,add_assoc (four (part f i)) (ev (g i)),add_assoc (four (part f i)),
      comm (ev (g i)),← add_assoc,← add_assoc,add_assoc (plus (four (part f i)) (ev B)),comm (ev (g i)) B,← add_assoc,add_assoc (four (part g i)),comm (ev (g i)),
      ← add_assoc,← four_add]
  exact monoL _ (ll (room (refl B) _) (four_le (ih (ll (.inr (next i)) l))))

/-- The geometric tail costs at most one digit in the scale of the
earlier horizon. The shift may exceed every standard natural. -/
theorem tail (h : Inside f) (u : ∀ i, f i ≤ B) (n m : N M) :
    stretch (part f n) (ev m) ≤ part f (plus n m) ∧
    plus (part f (plus n m)) B ≤ stretch (plus (part f n) B) (ev m) := by
  apply D.ind (r:=fun t =>
    stretch (part f n) (ev t) ≤ part f (plus n t) ∧
    plus (part f (plus n t)) B ≤ stretch (plus (part f n) B) (ev t)) _ _ _ m
  · let t := Num.norm (V.root M)
    let d := partD h ((Num.const n).add t)
    exact ((stretchD (Num.const _) (t.add t)).le d).and
      ((d.add (Num.const _)).le (stretchD (Num.const _) (t.add t)))
  · simp only [ev0,stretch_zero,p0]
    exact ⟨refl _,refl _⟩
  rintro i ⟨l,r⟩
  rw [ps,part_s h,shift_pair,shift_pair]
  exact ⟨ll (four_le l) (leP _ _),ll (room (u _) _) (four_le r)⟩

theorem part_vanish (h : Inside f) (u : ∀ i, i < n → f i = 0) : part f n = 0 := by
  apply D.ind (r:=fun t => t ≤ n → part f t = 0) _ (fun _ => part_zero h) _ n (refl _)
  · let t := Num.norm (V.root M)
    exact (t.le (Num.const _)).imp ((partD h t).eq (Num.const _))
  intro i ih l
  rw [part_s h,ih (ll (.inr (next _)) l),u _ (Sle.mp l),four,ev0,ev0,p0]

theorem part_after (h : Inside f) (u : ∀ i, f i ≤ B) (z : ∀ i, i < m → f i = 0)
    (n : N M) : stretch (part f n) (ev m) ≤ stretch B (ev n) := by
  have a := (tail h u n m).1
  rw [comm n m] at a
  have l := ll a (ll (leP _ _) (tail h u m n).2)
  rwa [part_vanish h z,zp] at l

theorem part_pos (h : Inside f) (u : 0 < f n) : 0 < part f (S n) := by
  rw [part_s h]
  exact tll u (ll (leP _ _) (leQ _ _))

theorem shift_inside (h : Inside f) (k : N M) : Inside (fun i => stretch (f i) k) :=
  graph_exists (stretchD ((FnV.fixed h).call (Num.norm (V.root M))) (Num.const _))

theorem bounds (h : Inside f) (g' : Inside g) (u : ∀ i, f i ≤ pow p)
    (n m : N M) (v : ∀ i, i < m → stretch (f i) q ≤ stretch (plus (g i) B) p) :
    stretch (part f n) (plus q (ev m)) ≤
      stretch (plus (plus (part g m) (stretch B (ev m))) (pow q)) (plus p (ev n)) := by
  have r := ll (tail h u n m).1 (by
    rw [comm n m]; exact ll (leP _ _) (tail h u m n).2)
  have c := part_compare (n:=m) (B:=stretch B p) (shift_inside h q) (shift_inside g' p)
    (fun i l => by rw [← stretch_add]; exact v i l)
  rw [← part_scaled h,← part_scaled g',stretch_swap B p] at c
  have e := sum_mono (ll (leP _ _) c) (.inl (scaled_pow p q))
  rw [← stretch_add,← stretch_add,← stretch_add] at e
  rw [stretch_assoc,stretch_swap,stretch_assoc _ p]
  apply ll (stretch_mono q r)
  rw [stretch_swap _ (ev n)]
  exact stretch_mono _ e

end RR.Internal.Radius
