import MartinLR.Grid.Streams
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 60000
set_option maxRecDepth 600
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
variable {P Q : N M → Prop} {F : Real M → N M}

def toggle (P : N M → Prop) (x : Real M) :=
  tape (fun j => if P j then other (IU823FO.bit x j) else IU823FO.bit x j)

theorem toggleD (u : LocalPred M P) : Transform (toggle P) := by
  intro Γ A X x
  let j := Num.norm (V.last A)
  let b := IU821FO.bitD x.up j
  exact FnV.tape (Num.cond (u j) (otherD b) b)

theorem toggleDyn {U : Γ → N M → Prop} {Y : Γ → Real M}
    (u : D A.up (fun z => U z.1 (asN M z.2))) (y : RV A Y) :
    RV A (fun z => toggle (U z) (Y z)) := by
  let j := Num.norm (V.last A)
  let b := IU821FO.bitD y.up j
  exact FnV.tape (t:=fun z i => if U z i then other (IU823FO.bit (Y z) i)
    else IU823FO.bit (Y z) i) (Num.cond u (otherD b) b)

theorem toggle_bit (u : LocalPred M P) (x : Real M) (i : N M) :
    IU823FO.bit (toggle P x) i = if P i then other (IU823FO.bit x i) else IU823FO.bit x i := by
  let j := Num.norm (V.root M)
  let b := IU821FO.bitD (RV.const x) j
  have h : Inside (fun j => if P j then other (IU823FO.bit x j) else IU823FO.bit x j) :=
    graph_exists (Num.cond (u j) (otherD b) b)
  rw [toggle,h.bit_tape]
  split
  · simp only [other,IU823FO.bool]
    split <;> simp [Energy.unit_ne]
  exact bit_bool _ _

theorem translate (c : Coins m) (p : LocalPred M P) (g : Measured F)
    (l : Window c.width F) :
    Energy.mass c (fun x => F (toggle P x)) = Energy.mass c F := by
  refine reflect (T:=toggle P) c g l (toggleD (P:=P) p) ?_ ?_
  · intro x
    apply Real.by_bit
    intro k
    rw [toggle_bit p,toggle_bit p]
    by_cases h : P k
    · rcases alternatives x k with a|a <;> simp [h,a,other,Energy.unit_ne]
    simp only [ite_eq_right h]
  intro x y e k h
  rw [toggle_bit p,toggle_bit p,e _ h]

def shifted (P : N M → Prop) (y : Real M) (k : N M) := ¬P k ∧ IU823FO.bit y k = 1
theorem shiftedD (u : LocalPred M P) (y : Real M) : LocalPred M (shifted P y) :=
  fun k => (u k).neg.and ((IU821FO.bitD (RV.const _) k).eq (Num.const _))

theorem xor_fill (p : LocalPred M P) (x y : Real M) :
    fill P x (toggle (fun j => IU823FO.bit x j = 1) y) = toggle (shifted P y) x := by
  have v : LocalPred M (fun j => IU823FO.bit x j = 1) :=
    fun k => (IU821FO.bitD (RV.const _) k).eq (Num.const _)
  apply Real.by_bit
  intro i
  rw [fill_bit p,toggle_bit v,toggle_bit (shiftedD p _)]
  by_cases h : P i
  · simp [shifted,h]
  rcases alternatives x i with a|a <;> rcases alternatives y i with b|b <;>
    simp [shifted,h,a,b,other,Energy.unit_ne,Ne.symm (Energy.unit_ne (M:=M))]

theorem fill_window (p : LocalPred M P) (x : Real M) (l : Window k F) :
    Window k (fun y => F (fill P x y)) := by
  intro y z e
  apply l
  intro j h
  rw [fill_bit p,fill_bit p,e _ h]

/-- Independence of the complementary coordinates by two translations
    on the finite coin space. P can be any coded set of coordinates. -/
theorem fair_fill (c : Coins m) (p : LocalPred M P) (g : Measured F)
    (l : Window c.width F) :
    Energy.mass c (fun x => Energy.mass c (fun y => F (fill P x y))) =
      m*Energy.mass c F := by
  let T := fun i j => F (toggle (shifted P (Energy.point c j)) (Energy.point c i))
  have v : Matrix T := by
    intro Γ A I J i j
    let t := Num.norm (V.last A)
    exact g (toggleDyn (U:=fun z => shifted P (Energy.point c (J z)))
      ((p t).neg.and ((IU821FO.bitD (Energy.pointD c j.up) t).eq (Num.const 1))) (Energy.pointD c i))
  have e : (fun i => Energy.mass c (fun y => F (fill P (Energy.point c i) y))) =
      fun i => sigma m (T i) := by
    funext i
    let x := Energy.point c i
    have b : LocalPred M (fun j => IU823FO.bit x j = 1) :=
      fun j => (IU821FO.bitD (RV.const _) j).eq (Num.const _)
    have y : Measured (fun z => F (fill P x z)) := fun z => g (fillD p (RV.const _) z)
    have h := translate (P:=fun j => IU823FO.bit x j = 1) (F:=fun z => F (fill P x z)) c b y (fill_window p x l)
    simp only [xor_fill p] at h
    exact h.symm
  change sigma m (fun i => Energy.mass c (fun y => F (fill P (Energy.point c i) y))) = _
  rw [e,interchange v]
  change sigma m (fun j => sigma m (fun i => T i j)) = sigma m (fun _ => Energy.mass c F)
  apply congrArg (sigma m)
  funext j
  exact translate (P:=shifted P (Energy.point c j)) (F:=F) c (shiftedD p _) g l

def score (c : Coins m) (P : N M → Prop) (F : Real M → N M) (x : Real M) :=
  Energy.mass c (fun y => F (fill P x y))

theorem scoreD (c : Coins m) (p : LocalPred M P) (g : Measured F) :
    Measured (score c P F) := by
  intro Γ A X x
  exact massD c (f:=fun z y => F (fill P (X z) y))
    (g (fillD p x.up (Energy.pointD c (Num.norm (V.last _)))))

/-- Tower identity for arbitrary nested cuts on the actual array coordinates. -/
theorem tower (c : Coins m) (p : LocalPred M P) (q : LocalPred M Q)
    (sub : ∀ i, P i → Q i) (g : Measured F) (l : Window c.width F) (x : Real M) :
    score c P (score c Q F) x = m*score c P F x := by
  have e (y z : Real M) : fill Q (fill P x y) z = fill P x (fill Q y z) := by
    apply Real.by_bit
    intro k
    rw [fill_bit q,fill_bit p,fill_bit p,fill_bit q]
    by_cases h : P k
    · simp only [ite_eq_left h,ite_eq_left (sub _ h)]
    simp only [ite_eq_right h]
  have y : Measured (fun z => F (fill P x z)) := fun z => g (fillD p (RV.const _) z)
  unfold score
  simp only [e]
  exact fair_fill (P:=Q) (F:=fun z => F (fill P x z)) c q y (fill_window (P:=P) (F:=F) p x l)
end Schedule

end MartinLR.Grid
