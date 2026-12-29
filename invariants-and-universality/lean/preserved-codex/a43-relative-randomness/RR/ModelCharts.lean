import RR.ModelReader
import RR.ModelWeighted

/-! A coordinate query i asks whether a signed dyadic affine form is
positive. Its components are the coordinate number, two offsets, the
exponent p and a sign. The form is ±2^p x + a - b. The same syntax
expresses strict comparisons of the form to any positive dyadic.
The common source tape supplies digit choices 0 or 3 in base four,
so two distinct source tapes leave disjoint closed intervals. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Chart
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i j : Γ → N M}
variable {B r s : Real M} {k n m t l : N M} {a b c d : Fn M}

def compareAt (i t u n : N M) :=
  let y := hi i
  let p := lo (hi (hi y))
  let sign := hi (hi (hi y))
  let f := stretch (lo y) n
  let g := stretch (lo (hi y)) n
  if t = 0 then cp (lo i) (cp (plus g u) (cp f (cp (plus p n) (if sign = 0 then 1 else 0))))
  else cp (lo i) (cp f (cp (plus g u) (cp (plus p n) sign)))

theorem comparePC (u : Computes (Null M) a) (v : Computes (Null M) b)
    (w : Computes (Null M) c) (h : Computes (Null M) d) :
    Computes (Null M) (fun z => compareAt (a z) (b z) (c z) (d z)) := by
  let y := u.right
  have p := y.right.right.left.add h
  have sg := y.right.right.right
  have f := shiftPC y.left h
  have g := (shiftPC y.right.left h).add w
  exact v.ifz (u.left.pair (g.pair (f.pair (p.pair (sg.ifz (kon _) (kon _))))))
    (u.left.pair (f.pair (g.pair (p.pair sg))))

def BoundAt (B : Real M) (i t u n : N M) := bit B (compareAt i t u n) = 1

/-- Rounded, located, separated cuts. The order and rescaling laws only
concern two neighboring precisions. No name, test, or selector belongs
to this data. -/
structure Coordinates (B : Real M) : Prop where
  origin : ∀ i n, BoundAt B i 1 0 n ↔ bit B i = 1
  margin : ∀ i, bit B i = 1 → ∃ n, BoundAt B i 1 1 n
  low : ∀ i n x y, x ≤ y → BoundAt B i 1 y n → BoundAt B i 1 x n
  high : ∀ i n x y, x ≤ y → BoundAt B i 0 x n → BoundAt B i 0 y n
  shift : ∀ i t x n, BoundAt B i t x n → BoundAt B i t (four x) (S (S n))
  separate : ∀ i x n, BoundAt B i 1 x n → ¬BoundAt B i 0 x n
  locate : ∀ i x y n, x < y → BoundAt B i 1 x n ∨ BoundAt B i 0 y n

def advance (r : Real M) (j u : N M) :=
  if bit r j = 0 then four u else S (S (S (four u)))

def path (r : Real M) (n : N M) := iter 0 (advance r) n

theorem pathPC (u : Computes (Null M) a) (v : Computes (Null M) b) :
    Computes (Null M) (fun z => path (sample (a z)) (b z)) := by
  have t := ident (o:=Null M) |>.right.right
  have w := (t.add t).add (t.add t)
  exact loop (s:=fun z => advance (sample (a z))) v (kon 0)
    ((samplePC (u.ap ident.left) ident.right.left).ifz w w.succ.succ.succ)

theorem advanceDef (r : Real M) : Step (advance r) := by
  intro Γ A i j u v
  have w := (v.add v).add (v.add v)
  exact Num.cond ((bitD (RV.const r) u).eq (Num.const 0)) w w.s.s.s

theorem pathD (v : RV A x) (u : Num A i) : Num A (fun z => path (x z) (i z)) := by
  let t := Num.norm (V.last A.up)
  have w := (t.add t).add (t.add t)
  exact Num.iter (s:=fun z => advance (x z)) (Num.const 0) u
    (Num.cond ((bitD v.up.up (Num.norm (V.last _)).up).eq (Num.const 0)) w w.s.s.s)

theorem path_local (e : Agree r s n) : path r n = path s n := by
  apply D.ind (r:=fun i => Agree r s i → path r i = path s i) _ _ _ n e
  · let t := Num.norm (V.root M)
    exact (agreeD (RV.const _) (RV.const _) t).imp
      ((pathD (RV.const _) t).eq (pathD (RV.const _) t))
  · intro _
    rw [path,path,iter_zero _ (advanceDef r),iter_zero _ (advanceDef s)]
  intro i h t
  rw [path,path,iter_succ _ (advanceDef r),iter_succ _ (advanceDef s)]
  change advance r i (path r i) = advance s i (path s i)
  rw [advance,advance,h (t.mono (.inr (next _))),t i (next _)]

def ask (j t : N M) (r : Real M) (n : N M) :=
  compareAt (lo j) t (if t = 0 then path r n else S (path r n)) (plus (hi j) (ev n))

def Sees (B : Real M) (j t : N M) (r : Real M) (n : N M) :=
  bit B (ask j t r n) = 1

theorem askPC (u : Computes (Null M) a) (v : Computes (Null M) b)
    (w : Computes (Null M) c) (h : Computes (Null M) d) :
    Computes (Null M) (fun z => ask (a z) (b z) (sample (c z)) (d z)) :=
  comparePC u.left v (v.ifz (pathPC w h) (pathPC w h).succ) (u.right.add (h.add h))

theorem seesD (B : Real M) (u : Num A i) (t : N M) (v : RV A x) (w : Num A j) :
    D A (fun z => Sees B (i z) t (x z) (j z)) := by
  have f := (FnV.fixed (askPC (M:=M) ident.left (kon t) ident.right.left ident.right.right).1).call
    (u.cp ((cylD v w).cp w))
  apply D.congr ((bitD (RV.const B) f).eq (Num.const 1))
  intro z
  simp only [lo_cp,hi_cp,Sees,ask,path_local (agreeCyl (sample_mem (Cyl (x z) (j z))))]

theorem sees_yes : Sees B k 1 r n ↔
    BoundAt B (lo k) 1 (S (path r n)) (plus (hi k) (ev n)) := by
  simp only [Sees,ask,BoundAt,ite_eq_right nz]

theorem sees_no : Sees B k 0 r n ↔
    BoundAt B (lo k) 0 (path r n) (plus (hi k) (ev n)) := by
  simp only [Sees,ask,BoundAt,ite_true]

theorem four_s (z : N M) : four (S z) = S (S (S (S (four z)))) := by
  rw [four,evS,evS,evS]
  rfl

theorem persists (c : Coordinates B) (l : n ≤ m) (v : Sees B k t r n) :
    Sees B k t r m := by
  apply D.ind (r:=fun i => n ≤ i → Sees B k t r i) _ _ _ m l
  · let f := Num.norm (V.root M)
    exact ((Num.const n).le f).imp (seesD B (Num.const k) t (RV.const r) f)
  · intro h
    rwa [← anti h (zle _)]
  intro i g e
  rcases e with e|e
  · rwa [← e]
  have u := g (ltS.mp e)
  have y : path r (S i) = advance r i (path r i) := iter_succ _ (advanceDef r) _
  unfold Sees ask at u ⊢
  rw [evS,ps,ps,y,advance]
  by_cases a : t = 0
  · subst t
    rw [ite_eq_left rfl] at u ⊢
    apply c.high _ _ _ _ _ (c.shift _ _ _ _ u)
    split
    · exact refl _
    exact .inr (trans (next _) (trans (next _) (next _)))
  rw [ite_eq_right a] at u ⊢
  have e (i x p : N M) : compareAt i t x p = compareAt i 1 x p := by
    simp only [compareAt,ite_eq_right a,ite_eq_right nz]
  rw [e] at u ⊢
  apply c.low _ _ _ _ _ (c.shift _ _ _ _ u)
  rw [four_s]
  split
  · exact .inr (trans (next _) (trans (next _) (next _)))
  exact refl _

end RR.Internal.Chart
