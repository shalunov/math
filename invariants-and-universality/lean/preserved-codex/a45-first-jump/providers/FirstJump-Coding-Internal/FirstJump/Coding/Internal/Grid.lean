import FirstJump.Coding.Internal.Sums
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Coding.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
open IU8114 RR.Internal RR.Internal.Rounding
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

def mass (q : N M) := stretch (pow q) q
def volume (q : N M) := stretch (mass q) q
def dotp (q : N M) (f g : Fn M) := accum (fun i => times (f i) (g i)) (pow q)
def power (q : N M) (f g : Fn M) :=
  accum (fun i => square (distance (f i) (g i))) (pow q)
def normOne (q : N M) (f g : Fn M) := accum (fun i => distance (f i) (g i)) (pow q)

theorem massD (q : Num A I) : Num A (fun z => mass (I z)) := stretchD (powerD q) q

theorem volumeD (q : Num A I) : Num A (fun z => volume (I z)) := stretchD (massD q) q

theorem dotD (q : Num A I) (a : FnV A F) (b : FnV A G) :
    Num A (fun z => dotp (I z) (F z) (G z)) :=
  let i := Num.norm (V.last A)
  sumD (F:=fun z i => times (F z i) (G z i)) (powerD q)
    (timesD (a.up.call i) (b.up.call i))

theorem powerDef (q : Num A I) (a : FnV A F) (b : FnV A G) :
    Num A (fun z => power (I z) (F z) (G z)) :=
  let i := Num.norm (V.last A)
  let t := absD (a.up.call i) (b.up.call i)
  sumD (F:=fun z i => square (distance (F z i) (G z i))) (powerD q) (timesD t t)

theorem normD (q : Num A I) (a : FnV A F) (b : FnV A G) :
    Num A (fun z => normOne (I z) (F z) (G z)) :=
  let i := Num.norm (V.last A)
  sumD (F:=fun z i => distance (F z i) (G z i)) (powerD q)
    (absD (a.up.call i) (b.up.call i))

/-- A definable array of dyadic finite-dimensional approximants to H.
Rows at resolution q have pow q entries and denominator pow q. -/
def GridDef (H : N M → Real M → N M → Fn M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J X}, Num A I → RV A X → Num A J →
    FnV A (fun z => H (I z) (X z) (J z))

/-- Only pairings with one fixed column are tested. The quantifier over
precision is internal. No choice of markers is part of this interface. -/
def Weak (H : N M → Real M → N M → Fn M) :=
  ∀ n y z k, ∃ m, ∀ x, Agree x y m → Later fun q =>
    stretch (distance (dotp q (H n z q) (H n x q)) (dotp q (H n z q) (H n y q))) k ≤ volume q

structure Majorant (H : N M → Real M → N M → Fn M) : Prop where
  internal : GridDef H
  box : ∀ n x q i, i < pow q → H n x q i ≤ pow q
  mean : ∀ n x, Later fun q => stretch (accum (H n x q) (pow q)) n ≤ mass q
  weak : Weak H

theorem GridDef.row (h : GridDef H) (n : N M) (x : Real M) (q : N M) : Inside (H n x q) :=
  (h (A:=base M) (Num.const n) (RV.const x) (Num.const q)).internal M.empty

def SeqD (Z : N M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I}, Num A I → RV A (fun z => Z (I z))

def Vary (A : Ctx M Γ) (Z : Γ → N M → Real M) :=
  RV A.up.up (fun z => Z z.1.1 (asN M z.2))

def rows (H : N M → Real M → N M → Fn M) (Z : N M → Real M) (n q m i : N M) :=
  accum (fun r => H n (Z r) q i) m

theorem rowsD (a : GridDef H) (z : Vary A Z') (n : Num A I) (q : Num A J) (m : Num A K) :
    FnV A (fun u => rows H (Z' u) (I u) (J u) (K u)) := by
  let t := Num.norm (V.last A)
  apply sumD (F:=fun u r => H (I u.1) (Z' u.1 r) (J u.1) (asN M u.2)) m.up
  exact (a n.up.up z q.up.up).call t.up

theorem SeqD.fixed (h : SeqD Z) : Vary A (fun _ => Z) := h (Num.norm (V.last A.up))

theorem byIndex (a : GridDef H) (z : SeqD Z) (n q i : N M) : Inside (fun r => H n (Z r) q i) :=
  graph_exists ((a (Num.const n) (z (Num.norm (V.root M))) (Num.const q)).call (Num.const i))

theorem rows_in (a : GridDef H) (z : SeqD Z) (n q m : N M) :
    Inside (rows H Z n q m) :=
  graph_exists (sumD (F:=fun u r => H n (Z r) q (asN M u)) (Num.const m)
    ((a (Num.const n) (z (Num.norm (V.last (base M)))) (Num.const q)).call
      (Num.norm (V.root M)).up))

theorem rows_zero (a : GridDef H) (z : SeqD Z) (n q : N M) :
    rows H Z n q 0 = (fun _ => 0) := funext fun i => accum_zero (byIndex a z _ _ i)

theorem rows_s (a : GridDef H) (z : SeqD Z) (n q m : N M) :
    rows H Z n q (S m) = fun i => plus (rows H Z n q m i) (H n (Z m) q i) :=
  funext fun i => accum_s (byIndex a z _ _ i) _

theorem constSeq (x : Real M) : SeqD (fun _ => x) := fun _ => RV.const x

theorem rows_const (H : N M → Real M → N M → Fn M) (x : Real M) (n q j : N M) :
    rows H (fun _ => x) n q (pow j) = fun i => stretch (H n x q i) j :=
  funext fun _ => sum_const _ _

theorem dot_add (a : Inside f) (b : Inside g) (c : Inside h) (q : N M) :
    dotp q (fun i => plus (f i) (g i)) h = plus (dotp q f h) (dotp q g h) := by
  unfold dotp
  simp only [add_times]
  exact sum_add (mult_in a c) (mult_in b c) _

theorem dot_zero (q : N M) (h : Fn M) : dotp q (fun _ => 0) h = 0 := by
  have e (a : N M) : times 0 a = 0 := by rw [times_comm,times_zero]
  unfold dotp
  simp only [e,sum_const,zero_stretch]

end FirstJump.Coding.Internal
