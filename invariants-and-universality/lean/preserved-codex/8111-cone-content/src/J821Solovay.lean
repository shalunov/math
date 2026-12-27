import J821Choice
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

/- A ban is a finite binary mask on natural word names. All words
with names below lo t for which look t is nonzero are banned. -/
def Mask (t w : N M) := w < lo t ∧ look t w ≠ 0
def Banned (t : N M) (a : Real M) := ∃ w, Mask t w ∧ InCyl a w
def finiteOpen (t : N M) : Real M :=
  tape (fun i => if Mask t (hi i) then 1 else 0)
def Bound (B : Real M) (j : N M) :=
  ∀ n, ∃ e : M.obj,
    (∀ u, Slot B j n u → Level n (val M e u)) ∧
    ∀ u v, Slot B j n u → Slot B j n v → val M e u = val M e v → u = v
def Legal (t j : N M) := Bound (finiteOpen t) j
def exponent (k n : N M) := plus k (plus (S n) (ev (S n)))
def Safe (k : N M) (q : Fn M) := ∀ i, Legal (q i) (exponent k i)
def fstReal (p : Fn M) := tape (M:=M) (fun i => lo (p i))
def sndReal (p : Fn M) := witness p

def Solovay (R : M.obj) (B : Real M) (k : N M) (p q : Fn M) :=
  Safe k q → ¬ OpenAt B 0 (fstReal p) ∧ Rel R (fstReal p) (sndReal p) ∧
    ∀ i, ¬ Banned (q i) (fstReal p)

theorem maskD (a : Num A i) (b : Num A j) :
    D A (fun t => Mask (i t) (j t)) :=
  (b.lt a.lo).and ((a.look b).eq (Num.const 0)).neg
theorem bannedD (a : Num A i) (b : RV A x) :
    D A (fun t => Banned (i t) (x t)) := by
  apply D.exN
  let w := Num.norm (V.last A)
  exact (maskD a.up w).and (inCylD b.up w)
theorem finiteOpenD (a : Num A i) : RV A (fun t => finiteOpen (i t)) :=
  FnV.tape (t:=fun t u => if Mask (i t) (hi u) then 1 else 0)
    (Num.cond (maskD a.up (Num.norm (V.last _)).hi) (Num.const _) (Num.const _))

theorem finiteOpen_mark (t j w : N M) : Mark (finiteOpen t) j w ↔ Mask t w := by
  have h : Inside (fun i => if Mask t (hi i) then (1:N M) else 0) :=
    graph_exists (Num.cond (maskD (Num.const _) (Num.norm (V.root _)).hi)
      (Num.const _) (Num.const _))
  rw [Mark,finiteOpen,h.spec.2]
  by_cases a : Mask t w <;> simp [hi_cp,a,nz]
theorem finiteOpen_eq (t j : N M) (a : Real M) :
    OpenAt (finiteOpen t) j a ↔ Banned t a := by
  simp only [OpenAt,finiteOpen_mark,Banned]

theorem boundD (a : RV A x) (b : Num A i) : D A (fun t => Bound (x t) (i t)) := by
  apply D.allN; apply D.ex
  let j := b.up.up
  let n := (Num.norm (V.last A)).up
  let e := V.last A.up
  let u := Num.norm (V.last A.up.up)
  let v := Num.norm (V.last A.up.up.up)
  have hu := slotD a.up.up.up j.up n.up u
  have eu := Num.val e.up u
  apply D.and
  · apply D.allN
    exact hu.imp (levelD n.up eu)
  · apply D.allN; apply D.allN
    exact hu.up.imp ((slotD a.up.up.up.up j.up.up n.up.up v).imp
      ((eu.up.eq (Num.val e.up.up v)).imp (u.up.eq v)))

variable {t : Γ → Fn M}
theorem safeD (b : Num A i) (a : FnV A t) : D A (fun z => Safe (i z) (t z)) := by
  apply D.allN
  let n := Num.norm (V.last A)
  exact boundD (finiteOpenD (a.up.call n)) (b.up.add (n.s.add (n.s.add n.s)))
theorem fstD (a : FnV A t) : RV A (fun z => fstReal (t z)) :=
  FnV.tape (t:=fun z i => lo (t z i)) (a.up.call (Num.norm (V.last _))).lo
theorem sndD (a : FnV A t) : RV A (fun z => sndReal (t z)) := a.response.tape

theorem solovay_def (R : M.obj) (B : Real M) (k : N M) :
    PayDef M (Solovay R B k) := by
  intro Γ A f g a b
  let p := FnV.rd a
  let q := FnV.rd b
  apply D.imp (safeD (Num.const _) q)
  apply D.and (openD (RV.const _) (Num.const _) (fstD p)).neg
  apply D.and (relD (V.const _) (fstD p) (sndD p))
  apply D.allN
  exact (bannedD (q.up.call (Num.norm (V.last _))) (fstD p).up).neg

theorem empty_mask (w : N M) : ¬Mask 0 w := by
  rintro ⟨e,_⟩; rw [lo_zero] at e; exact lt0 _ e
theorem empty_legal (k : N M) : Legal 0 k := by
  intro n
  have e (u) : ¬Slot (finiteOpen 0) k n u := by
    rintro ⟨_,_,_,⟨_,_,w,_,m,_⟩,_⟩
    exact empty_mask _ ((finiteOpen_mark _ _ _).mp m)
  exact ⟨M.empty,fun u h => (e u h).elim,fun u _ h => (e u h).elim⟩

def IWins (R : M.obj) (B : Real M) (k : N M) (s : Fn M) :=
  ∀ p q, Inside p → Inside q → PlaysI s p q → Solovay R B k p q
def IIWins (R : M.obj) (B : Real M) (k : N M) (s : Fn M) :=
  ∀ p q, Inside p → Inside q → PlaysII s p q → ¬ Solovay R B k p q

theorem solovay_determined (ad : AD M) (R : M.obj) (B : Real M) (k : N M) :
    (∃ s, Inside s ∧ IWins R B k s) ∨ (∃ s, Inside s ∧ IIWins R B k s) :=
  determine ad (solovay_def R B k)

end IU821FO

