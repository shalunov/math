import IU862NativeProductSplit

/-! Internally finite products of actual coded row-cylinder masses.
The arithmetic operations are graphs on the physical scalar carrier;
no independent or countably additive product is assumed. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5500

def Apply2 (M : Model.{u}) (op x y : M.obj) := read M op (M.ordered x y)

theorem vApply2 {Γ : Type u} {A : Ctx M Γ} {x y : Γ → M.obj}
    (op : M.obj) (dx : V A x) (dy : V A y) :
    V A (fun t => Apply2 M op (x t) (y t)) := (V.const op).rd (dx.ord dy)

structure ScalarProduct (M : Model.{u}) (T one add mul : M.obj) : Prop where
  one_mem : M.mem one T
  add_maps : Maps M (ProdObj M T T) T add
  mul_maps : Maps M (ProdObj M T T) T mul
  one_mul : ∀ {a}, M.mem a T → Apply2 M mul one a = a
  mul_one : ∀ {a}, M.mem a T → Apply2 M mul a one = a
  left_distrib : ∀ {a b c}, M.mem a T → M.mem b T → M.mem c T →
    Apply2 M mul a (Apply2 M add b c) = Apply2 M add (Apply2 M mul a b) (Apply2 M mul a c)
  right_distrib : ∀ {a b c}, M.mem a T → M.mem b T → M.mem c T →
    Apply2 M mul (Apply2 M add a b) c = Apply2 M add (Apply2 M mul a c) (Apply2 M mul b c)

theorem scalar_mul_mem {T one add mul a b : M.obj} (op : ScalarProduct M T one add mul)
    (ha : M.mem a T) (hb : M.mem b T) : M.mem (Apply2 M mul a b) T :=
  op.mul_maps.2 _ (pair_mem ha hb)

def MulTrace (M : Model.{u}) (T one mul F : M.obj) (n : N M) (g : M.obj) :=
  Maps M M.omega T g ∧ read M g (0 : N M).v = one ∧
    ∀ j : N M, j < n → read M g (S j).v = Apply2 M mul (read M g j.v) (read M F j.v)

variable {Γ : Type u} {A : Ctx M Γ}

theorem dMulTrace (T one mul : M.obj) {F g : Γ → M.obj} {n : Γ → N M}
    (dF : V A F) (dg : V A g) (dn : Num A n) :
    D A (fun t => MulTrace M T one mul (F t) (n t) (g t)) := by
  apply D.and (dMaps dg)
  apply D.and ((dg.rd (Num.const (0 : N M)).v).eq (V.const one))
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt dn.up).imp ((dg.up.rd j.s.v).eq
    (vApply2 mul (dg.up.rd j.v) (dF.up.rd j.v)))

theorem mulTrace_exists {T one add mul F : M.obj} (op : ScalarProduct M T one add mul)
    (w : Maps M M.omega T F) (n : N M) : ∃ g, MulTrace M T one mul F n g := by
  apply D.ind (r:=fun n => ∃ g, MulTrace M T one mul F n g) _ _ _ n
  · apply D.ex
    exact dMulTrace T one mul (V.const F) (V.last (base M)) (Num.norm (V.root M)).up
  · obtain ⟨g,h,e⟩ := realize M.omega T (fun _ => one) (V.const _) (fun _ _ => op.one_mem)
    exact ⟨g,h,e _ (0 : N M).ok,fun j h => (lt0 j h).elim⟩
  · rintro k ⟨g,hg,z,rec⟩
    let Next := fun i => if i = (S k).v then Apply2 M mul (read M g k.v) (read M F k.v) else read M g i
    have d : V (base M) Next := V.ite ((V.root M).eq (V.const _)) (V.const _)
      ((V.const g).rd (V.root M))
    obtain ⟨h,hh,e⟩ := realize M.omega T Next d (by
      intro x j
      unfold Next
      split
      · exact scalar_mul_mem op (hg.2 _ k.ok) (w.2 _ k.ok)
      · exact hg.2 _ j)
    refine ⟨h,hh,?_,?_⟩
    · rw [e _ (0 : N M).ok]
      unfold Next
      exact (ite_eq_right (fun g => sn k (N.ext g.symm))).trans z
    · intro i l
      rw [e _ (S i).ok,e _ i.ok]
      unfold Next
      rw [ite_eq_right (fun t => ne_of_lt l (N.ext t))]
      rcases ltS.mp l with rfl|p
      · rw [ite_eq_left rfl]
      · rw [ite_eq_right (fun t => ne_of_lt (ss.mpr p) (N.ext t)),rec _ p]

theorem mulTrace_congr {T one mul F G f g : M.obj} {n m : N M}
    (hf : MulTrace M T one mul F n f) (hg : MulTrace M T one mul G m g)
    (j : N M) (hn : j ≤ n) (hm : j ≤ m)
    (eq : ∀ i : N M, i < j → read M F i.v = read M G i.v) :
    read M f j.v = read M g j.v := by
  apply D.ind (r:=fun k => k ≤ n → k ≤ m →
    (∀ i : N M, i < k → read M F i.v = read M G i.v) → read M f k.v = read M g k.v)
    _ (fun _ _ _ => hf.2.1.trans hg.2.1.symm) _ j hn hm eq
  · let k := Num.norm (V.root M)
    apply D.imp (k.le (Num.const n))
    apply D.imp (k.le (Num.const m))
    apply D.imp
    · apply D.allN
      let i := Num.norm (V.last (base M))
      exact (i.lt k.up).imp (((V.const F).rd i.v).eq ((V.const G).rd i.v))
    · exact (((V.const f).rd k.v).eq ((V.const g).rd k.v))
  · intro k ih hn hm e
    have a := Sle.mp hn
    have b := Sle.mp hm
    rw [hf.2.2 k a,hg.2.2 k b,e _ (next _),
      ih (.inr a) (.inr b) (fun i hi => e i (ltS.mpr (.inr hi)))]

def FoldProduct (M : Model.{u}) (T one mul F : M.obj) (n : N M) :=
  pick M.empty (fun y => ∃ g, MulTrace M T one mul F n g ∧ y = read M g n.v)

theorem vFoldProduct (T one mul : M.obj) {F : Γ → M.obj} {n : Γ → N M}
    (dF : V A F) (dn : Num A n) : V A (fun t => FoldProduct M T one mul (F t) (n t)) := by
  apply V.pick (r:=fun t y => ∃ g, MulTrace M T one mul (F t) (n t) g ∧ y = read M g (n t).v)
    (V.const _)
  apply D.ex
  exact (dMulTrace T one mul dF.up.up (V.last _) dn.up.up).and
    ((V.last A).up.eq ((V.last _).rd dn.up.up.v))

theorem fold_of_trace {T one mul F f : M.obj} {n : N M}
    (hf : MulTrace M T one mul F n f) :
    FoldProduct M T one mul F n = read M f n.v := by
  apply pick_spec ⟨f,hf,rfl⟩
  rintro y ⟨g,hg,rfl⟩
  exact mulTrace_congr hg hf n (refl _) (refl _) (fun _ _ => rfl)

theorem fold_mem {T one add mul F : M.obj} (op : ScalarProduct M T one add mul)
    (w : Maps M M.omega T F) (n : N M) : M.mem (FoldProduct M T one mul F n) T := by
  obtain ⟨g,h⟩ := mulTrace_exists op w n
  rw [fold_of_trace h]
  exact h.1.2 _ n.ok

theorem fold_zero {T one add mul F : M.obj} (op : ScalarProduct M T one add mul)
    (w : Maps M M.omega T F) : FoldProduct M T one mul F 0 = one := by
  obtain ⟨g,h⟩ := mulTrace_exists op w 0
  rw [fold_of_trace h,h.2.1]

theorem fold_succ {T one add mul F : M.obj} (op : ScalarProduct M T one add mul)
    (w : Maps M M.omega T F) (n : N M) :
    FoldProduct M T one mul F (S n) =
      Apply2 M mul (FoldProduct M T one mul F n) (read M F n.v) := by
  obtain ⟨f,h⟩ := mulTrace_exists op w (S n)
  have h' : MulTrace M T one mul F n f := ⟨h.1,h.2.1,fun j b => h.2.2 j (ltS.mpr (.inr b))⟩
  rw [fold_of_trace h,fold_of_trace h',h.2.2 n (next _)]

theorem fold_congr {T one add mul F G : M.obj} (op : ScalarProduct M T one add mul)
    (u : Maps M M.omega T F) (v : Maps M M.omega T G) (n : N M)
    (eq : ∀ i : N M, i < n → read M F i.v = read M G i.v) :
    FoldProduct M T one mul F n = FoldProduct M T one mul G n := by
  obtain ⟨f,ff⟩ := mulTrace_exists op u n
  obtain ⟨g,gg⟩ := mulTrace_exists op v n
  rw [fold_of_trace ff,fold_of_trace gg]
  exact mulTrace_congr ff gg n (refl _) (refl _) eq

/-- Exact linearity in the unique refined row, over a genuinely
internal finite initial segment. No external finite enumeration. -/
theorem fold_split_at {T one add mul P F G : M.obj} (op : ScalarProduct M T one add mul)
    (p : Maps M M.omega T P) (f : Maps M M.omega T F) (g : Maps M M.omega T G)
    (i n : N M) (inN : i < n)
    (other : ∀ k : N M, k ≠ i → read M P k.v = read M F k.v ∧ read M P k.v = read M G k.v)
    (atI : read M P i.v = Apply2 M add (read M F i.v) (read M G i.v)) :
    FoldProduct M T one mul P n =
      Apply2 M add (FoldProduct M T one mul F n) (FoldProduct M T one mul G n) := by
  let Pn := FoldProduct M T one mul P
  let Fn := FoldProduct M T one mul F
  let Gn := FoldProduct M T one mul G
  have main (k : N M) : (i < k → Pn k = Apply2 M add (Fn k) (Gn k)) := by
    apply D.ind (r:=fun k => i < k → Pn k = Apply2 M add (Fn k) (Gn k)) _
      (fun h => (lt0 i h).elim) _ k
    · let j := Num.norm (V.root M)
      exact ((Num.const i).lt j).imp ((vFoldProduct T one mul (V.const P) j).eq
        (vApply2 add (vFoldProduct T one mul (V.const F) j) (vFoldProduct T one mul (V.const G) j)))
    · intro k ih h
      rcases ltS.mp h with e|l
      · subst k
        have a : FoldProduct M T one mul P i = FoldProduct M T one mul F i := fold_congr op p f i (fun j hj => (other j (ne_of_lt hj)).1)
        have b : FoldProduct M T one mul P i = FoldProduct M T one mul G i := fold_congr op p g i (fun j hj => (other j (ne_of_lt hj)).2)
        change FoldProduct M T one mul P (S i) =
          Apply2 M add (FoldProduct M T one mul F (S i)) (FoldProduct M T one mul G (S i))
        rw [fold_succ op p,fold_succ op f,fold_succ op g,atI,← a,← b]
        exact op.left_distrib (fold_mem op p i) (f.2 _ i.ok) (g.2 _ i.ok)
      · obtain ⟨a,b⟩ := other k (Ne.symm (ne_of_lt l))
        change FoldProduct M T one mul P (S k) =
          Apply2 M add (FoldProduct M T one mul F (S k)) (FoldProduct M T one mul G (S k))
        rw [fold_succ op p,fold_succ op f,fold_succ op g,← a,← b]
        change Apply2 M mul (Pn k) (read M P k.v) = _
        rw [ih l]
        exact op.right_distrib (fold_mem op f k) (fold_mem op g k) (p.2 _ k.ok)
  exact main n inN

end IU862.Native.Iteration.Raw
end
