import FirstJump.Coding.Internal.Energy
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

def children (y : Real M) (d e l i : N M) := child y d e (look l i)

theorem kidsD (y : RV A Y) (d : Num A I) (e : Num A J) (l : Num A K) :
    Vary A (fun z => children (Y z) (I z) (J z) (K z)) :=
  childD y.up.up d.up.up e.up.up (l.up.up.look (Num.norm (V.last A.up)))

theorem kids (y : Real M) (d e l : N M) : SeqD (children y d e l) :=
  fun i => childD (RV.const y) (Num.const d) (Num.const e) ((Num.const l).look i)

theorem sameD (y : RV A Y) : Vary A (fun z _ => Y z) := y.up.up

def GoodNode (H : N M → Real M → N M → Fn M) (y : Real M) (d e n m l : N M) :=
  Later fun q => power q (rows H (children y d e l) n q m) (rows H (fun _ => y) n q m)
    ≤ budget q m

def Fits (H : N M → Real M → N M → Fn M) (y : Real M) (d e n m l b : N M) :=
  Later fun q => LowCross q (rows H (children y d e l) n q m) (rows H (fun _ => y) n q m)
    (H n (child y d e b) q) (H n y q)

variable {E L B' : Γ → N M}
theorem nodeD (a : GridDef H) (y : RV A Y) (d : Num A I) (e : Num A E) (n : Num A J)
    (m : Num A K) (l : Num A L) :
    D A (fun z => GoodNode H (Y z) (I z) (E z) (J z) (K z) (L z)) := by
  apply laterD
  let q := Num.norm (V.last A)
  exact (powerDef q (rowsD a (kidsD y.up d.up e.up l.up) n.up q m.up)
    (rowsD a (sameD y.up) n.up q m.up)).le (budgetD q m.up)

theorem fitsD (a : GridDef H) (y : RV A Y) (d : Num A I) (e : Num A E) (n : Num A J)
    (m : Num A K) (l : Num A L) (b : Num A B') :
    D A (fun z => Fits H (Y z) (I z) (E z) (J z) (K z) (L z) (B' z)) := by
  apply laterD
  let q := Num.norm (V.last A)
  exact crossD q (rowsD a (kidsD y.up d.up e.up l.up) n.up q m.up)
    (rowsD a (sameD y.up) n.up q m.up) (a n.up (childD y.up d.up e.up b.up) q) (a n.up y.up q)

theorem rows_extend (a : GridDef H) (y : Real M) (d e n q m l b : N M) :
    rows H (children y d e (extendRow m l b)) n q (S m) =
      fun i => plus (rows H (children y d e l) n q m i) (H n (child y d e b) q i) := by
  rw [rows_s a (kids _ _ _ _)]
  funext i
  have t : children y d e (extendRow m l b) m = child y d e b := by
    rw [children,extend_eq _ _ (next _),ite_eq_right (ir _)]
  rw [t]
  apply congrArg (fun a => plus a _)
  apply sum_eq (byIndex a (kids _ _ _ _) _ _ _) (byIndex a (kids _ _ _ _) _ _ _)
  intro r hr
  rw [children,extend_eq _ _ (ltS.mpr (.inr hr)),ite_eq_left hr]
  rfl

theorem node_start (a : GridDef H) (y : Real M) (d e n l : N M) : GoodNode H y d e n 0 l := by
  apply Later.always
  intro q
  rw [rows_zero a (kids _ _ _ _),rows_zero (Z:=fun _ => y) a (constSeq y)]
  have g : square (distance (0:N M) 0) = 0 := by
    rw [distance,(IU823FO.cut_le _ _).mpr (refl _),p0,square,times_zero]
  unfold power budget
  simp only [g,sum_const,zero_stretch,times_zero]
  exact refl _

theorem node_succ (a : Majorant H) (r : GoodNode H y d e n m l) (t : Fits H y d e n m l b) :
    GoodNode H y d e n (S m) (extendRow m l b) := by
  have v : GridDef H := a.internal
  apply (Later.both r t).map
  intro q hq
  rw [rows_extend v,rows_s (Z:=fun _ => y) v (constSeq y),budget,times_s]
  have g := power_box (v.row n (child y d e b) q) (v.row n y q) (a.box _ _ _) (a.box _ _ _)
  exact ll (power_add (rows_in v (kids _ _ _ _) _ _ _)
    (rows_in (Z:=fun _ => y) v (constSeq y) _ _ _) (v.row _ _ _) (v.row _ _ _) hq.2 g)
      (monoL _ hq.1)

theorem inj_extend (v : OneOne (look l) m) (w : ∀ i, i < m → look l i < b) :
    OneOne (look (extendRow m l b)) (S m) := by
  intro i j a c h
  rw [extend_eq _ _ a,extend_eq _ _ c] at h
  rcases ltS.mp a with rfl|u <;> rcases ltS.mp c with rfl|t
  · rfl
  · rw [ite_eq_right (ir _),ite_eq_left t] at h
    exact (ne_of_lt (w _ t) h.symm).elim
  · rw [ite_eq_left u,ite_eq_right (ir _)] at h
    exact (ne_of_lt (w _ u) h).elim
  rw [ite_eq_left u,ite_eq_left t] at h
  exact v _ _ u t h

end FirstJump.Coding.Internal
