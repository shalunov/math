module

public import Forms

/-!
A triangular map has a polynomial iterate at all integer times.
Only earlier coordinates enter the error of a coordinate relative
to its initial value and prescribed linear drift.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

abbrev Vec (d : ℕ) := Fin d → ℤ

variable {d k : ℕ} {X Y : Type*} {V : Vars X} {x y : X} {a : X → ℤ}
  {f : X → ℚ} {z u : X → Vec d} {i j : Fin d}

def prior (z : X → Vec d) (i : Fin d) : Vars X :=
  {f | ∃ j < i, f = fun x => (z x j : ℚ)}

def lower (i : Fin d) := prior (id : Vec d → Vec d) i

def paired (i : Fin d) :=
  prior (Prod.fst : Vec d × Vec d → Vec d) i ∪ prior Prod.snd i

def Before (i : Fin d) (x y : Vec d) := ∀ j < i, x j = y j

def Regular (V : Vars X) (z : X → Vec d) := ∀ i, Integral V (fun x => z x i)

theorem Form.agree (h : Form V f) (e : ∀ w ∈ V, w x = w y) : f x = f y := by
  induction h with
  | var m => exact e _ m
  | const => rfl
  | add _ _ a b => dsimp only; rw [a,b]
  | mul _ _ a b => dsimp only; rw [a,b]

theorem Integral.agree (h : Integral V a) (e : ∀ w ∈ V, w x = w y) : a x = a y :=
  Int.cast_inj.mp (Form.agree (f := fun x => (a x : ℚ)) h e)

theorem Integral.up {a : Vec d → ℤ} (h : Integral (lower i) a) (e : i ≤ j) :
    Integral (lower j) a := by
  apply h.mono
  rintro _ ⟨l,v,rfl⟩
  exact .var ⟨l,v.trans_le e,rfl⟩

theorem Integral.earlier {a : Vec d → ℤ} (h : Integral (lower i) a)
    {x y : Vec d} (e : Before i x y) : a x = a y :=
  h.agree (by rintro _ ⟨j,p,rfl⟩; exact congrArg _ (e j p))

theorem Integral.onLower {a : Vec d → ℤ} (h : Integral (lower i) a)
    (r : ∀ j < i, Integral V (fun x => z x j)) : Integral V (fun x => a (z x)) := by
  apply h.subst (s := z)
  rintro _ ⟨j,e,rfl⟩
  exact r j e

theorem Integral.onPair {a : Vec d × Vec d → ℤ} (h : Integral (paired i) a)
    (r : ∀ j < i, Integral V (fun x => z x j)) (s : ∀ j < i, Integral V (fun x => u x j)) :
    Integral V (fun x => a (z x,u x)) := by
  apply h.subst (s := fun x => (z x,u x))
  rintro _ (⟨j,e,rfl⟩|⟨j,e,rfl⟩)
  · exact r j e
  exact s j e

theorem Integral.onTime {a : ℤ × Vec d → ℤ} {n : X → ℤ}
    (h : Integral (time (lower i)) a) (t : Integral V n)
    (r : ∀ j < i, Integral V (fun x => z x j)) : Integral V (fun x => a (n x,z x)) := by
  apply h.subst (s := fun x => (n x,z x))
  rintro _ (rfl|⟨_,⟨j,e,rfl⟩,rfl⟩)
  · exact t
  exact r j e

theorem Integral.coord (e : j < i) : Integral (lower i) (fun x => x j) :=
  Form.var ⟨j,e,rfl⟩

theorem Integral.pairLeft (e : j < i) : Integral (paired i) (fun x => x.1 j) :=
  Form.var (.inl ⟨j,e,rfl⟩)

theorem Integral.pairRight (e : j < i) : Integral (paired i) (fun x => x.2 j) :=
  Form.var (.inr ⟨j,e,rfl⟩)

theorem Integral.raised {a : ℤ × Vec d → ℤ} (h : Integral (time (lower j)) a)
    (e : j ≤ i) : Integral (time (lower i)) a := by
  apply h.mono
  rintro _ (rfl|⟨_,⟨l,p,rfl⟩,rfl⟩)
  · exact clock
  exact (Integral.coord (p.trans_le e)).fixed

theorem Integral.samePair {a : Vec d × Vec d → ℤ} (h : Integral (paired i) a)
    {x y u v : Vec d} (p : Before i x y) (q : Before i u v) : a (x,u) = a (y,v) := by
  apply h.agree
  rintro _ (⟨j,e,rfl⟩|⟨j,e,rfl⟩)
  · exact congrArg _ (p _ e)
  exact congrArg _ (q _ e)

theorem Integral.sameTime {a : ℤ × Vec d → ℤ} (h : Integral (time (lower i)) a)
    {x y : Vec d} (p : Before i x y) (n : ℤ) : a (n,x) = a (n,y) := by
  apply h.agree
  rintro _ (rfl|⟨_,⟨j,e,rfl⟩,rfl⟩)
  · rfl
  exact congrArg (fun z : ℤ => (z : ℚ)) (p _ e)

def Drift (slope : Vec d → Vec d) (step : Vec d → Vec d → Vec d) :=
  ∀ i, Integral (paired i) (fun p => step p.1 p.2 i - p.2 i - slope p.1 i)

def Law (start slope : Vec d → Vec d) (flow : ℤ → Vec d → Vec d) :=
  ∀ i, Integral (time (lower i)) (fun p => flow p.1 p.2 i - start p.2 i - p.1*slope p.2 i)

theorem iterate (start slope : Vec d → Vec d) (step : Vec d → Vec d → Vec d)
    (hs : ∀ i j, j < i → Integral (lower i) (fun x => start x j))
    (hl : ∀ i j, j < i → Integral (lower i) (fun x => slope x j))
    (h : Drift slope step) :
    ∃ flow : ℤ → Vec d → Vec d, Law start slope flow ∧
      (∀ x, flow 0 x = start x) ∧ ∀ n x, flow (n+1) x = step x (flow n x) := by
  let P (w : ℤ → Vec d → Vec d) (i : Fin d) :=
    Integral (time (lower i)) (fun p => w p.1 p.2 i - start p.2 i - p.1*slope p.2 i) ∧
    (∀ x, w 0 x i = start x i) ∧ ∀ n x, w (n+1) x i = step x (w n x) i
  have ex (k : ℕ) (bound : k ≤ d) : ∃ w, ∀ j : Fin d, j.val < k → P w j := by
    induction k with
    | zero => exact ⟨fun _ _ => 0,fun _ m => (Nat.not_lt_zero _ m).elim⟩
    | succ k ih =>
      obtain ⟨w,b⟩ := ih (by omega)
      let i : Fin d := ⟨k,bound⟩
      have older (j : Fin d) (e : j < i) :
          Integral (time (lower i)) (fun p => w p.1 p.2 j) := by
        have a := (b j e).1.raised e.le
        exact ((a.add (clock.mul (hl i j e).fixed)).add (hs i j e).fixed).congr
          fun _ => by ring
      have v := (h i).onPair (V := time (lower i)) (z := Prod.snd)
        (u := fun p => w p.1 p.2) (fun _ e => (Integral.coord e).fixed) older
      obtain ⟨g,mg,a,r⟩ := v.primitive
      let f (n : ℤ) (x : Vec d) : Vec d :=
        Function.update (w n x) i (g (n,x) + start x i + n*slope x i)
      have stay (n x) : Before i (f n x) (w n x) :=
        fun _ e => Function.update_of_ne e.ne _ _
      have follow (n x) (j : Fin d) (l : j ≤ i) : step x (f n x) j = step x (w n x) j +
          (f n x j - w n x j) := by
        have a := (h j).samePair (x := x) (y := x) (u := f n x) (v := w n x)
          (fun _ _ => rfl) (fun _ e => stay _ _ _ (e.trans_le l))
        dsimp only at a
        omega
      have val (n x) : f n x i = g (n,x) + start x i + n*slope x i :=
        Function.update_self _ _ _
      refine ⟨f,fun j hj => ?_⟩
      rcases (show j ≤ i from Nat.le_of_lt_succ hj).eq_or_lt with hji|hji
      · subst j
        refine ⟨mg.congr (fun p => ?_),fun x => ?_,fun n x => ?_⟩
        · rw [val]
          ring
        · rw [val,a]
          ring
        rw [val,follow _ _ _ le_rfl,val,r]
        dsimp only
        ring
      obtain ⟨z,u,v⟩ := b j hji
      refine ⟨z.congr (fun p => ?_),fun x => ?_,fun n x => ?_⟩
      · rw [stay _ _ _ hji]
      · rw [stay _ _ _ hji,u]
      rw [stay _ _ _ hji,follow _ _ _ hji.le,stay _ _ _ hji,v,sub_self,add_zero]
  obtain ⟨w,b⟩ := ex d le_rfl
  exact ⟨w,fun i => (b i i.isLt).1,fun x => funext fun i => (b i i.isLt).2.1 x,
    fun n x => funext fun i => (b i i.isLt).2.2 n x⟩

end Weiss.Box
