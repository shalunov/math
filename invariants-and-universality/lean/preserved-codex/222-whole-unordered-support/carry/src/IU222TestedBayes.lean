import IU222RatioCuts
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P Q : Real M → Prop} {X Y Z : Real M → Real M} {k m : N M}

theorem bayes_cut (p : Region M P) (q : Region M Q) (T : Real M → Prop)
    (t : Region M T) (a b : N M) :
    productCut (fun r => P r ∧ Q r) P (fun r => P r ∧ Q r ∧ T r)
        (fun r => P r ∧ Q r) a b ↔
    productCut (fun r => P r ∧ T r) P (fun r => P r ∧ Q r ∧ T r)
        (fun r => P r ∧ T r) a b := by
  have v : Region M (fun r => P r ∧ Q r ∧ T r) := fun r => (p r).and ((q r).and (t r))
  rw [product_chain v (fun r => (p r).and (q r)) p (fun _ h => ⟨h.1,h.2.1⟩),
      product_chain v (fun r => (p r).and (t r)) p (fun _ h => ⟨h.1,h.2.2⟩)]

/-- Words in both variables are parameters, independent of the input on
which the test is evaluated. In particular no mass of an exact observation
fiber is used to define a posterior. -/
def Cell (P : Real M → Prop) (X Y : Real M → Real M) (w v : N M) (s : Real M) :=
  P s ∧ InCyl (X s) w ∧ InCyl (Y s) v

def Digit (X : Real M → Real M) (b d j u : N M) (s : Real M) :=
  digitWord b d j (X s) = u

def Indexed (Y Z : Real M → Real M) (c : N M) (s : Real M) :=
  readIndex Y Z s = c

theorem cellDef (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    {w v : Γ → N M} {s : Γ → Real M} (a : Num A w) (l : Num A v) (u : RV A s) :
    D A (fun t => Cell P X Y (w t) (v t) (s t)) :=
  (p u).and ((inCylD (x u) a).and (inCylD (y u) l))

theorem digitDef (x : SignalD M X) {b d j u : Γ → N M} {s : Γ → Real M}
    (a : Num A b) (l : Num A d) (c : Num A j) (v : Num A u) (y : RV A s) :
    D A (fun t => Digit X (b t) (d t) (j t) (u t) (s t)) :=
  (cylD (lettersD a l c (x y)) l).eq v

theorem test_cell_bayes (h : ChangeData P X Y Z) (w v : N M)
    (T : Real M → Prop) (t : Region M T) (c a b : N M) :
    let B := Cell P X Y w v
    let I := Indexed Y Z c
    let R := fun s => B s ∧ I s ∧ T s
    productCut (fun s => B s ∧ I s) B R (fun s => B s ∧ I s) a b ↔
      productCut (fun s => B s ∧ T s) B R (fun s => B s ∧ T s) a b :=
  bayes_cut (P:=Cell P X Y w v) (Q:=Indexed Y Z c)
    (fun r => cellDef h.domain h.input h.left (Num.const _) (Num.const _) r)
    (fun r => (h.indexD r).eq (Num.const _)) T t a b

/-- Chain rule at the realized child, including the zero-mass case. -/
theorem digit_bayes (h : ChangeData P X Y Z) (r : Real M) (b d j m c a t : N M) :
    let v := Cyl (Y r) m
    let B := Cell P X Y (Cyl (X r) (baseAt b d j)) v
    let D := Cell P X Y (Cyl (X r) (baseAt b d (S j))) v
    let I := Indexed Y Z c
    let R := fun s => D s ∧ I s
    productCut (fun s => B s ∧ I s) B R (fun s => B s ∧ I s) a t ↔
      productCut D B R D a t := by
  intro v B D I R
  have p (w : N M) : Region M (Cell P X Y w v) :=
    fun r => cellDef h.domain h.input h.left (Num.const _) (Num.const _) r
  have g : Region M I := fun r => (h.indexD r).eq (Num.const _)
  have z : Region M R := fun r => (p _ r).and (g r)
  have sub (s) (u : D s) : B s := by
    have e := (agreeCyl u.2.1).mono (base_mono b d (.inr (next j)))
    refine ⟨u.1,(own _ _).transfer ?_,u.2.2⟩
    rwa [Cyl,lo_tab]
  have u : Region M (fun s => B s ∧ I s) := fun r => (p _ r).and (g r)
  rw [product_chain z u (p _) (fun s q => ⟨sub s q.1,q.2⟩),
    product_chain z (p _) (p _) (fun _ => And.left)]

def forecast (P : Real M → Prop) (X Y : Real M → Real M)
    (T : Real M → Prop) (w v a t : N M) :=
  ratio (fun s => Cell P X Y w v s ∧ T s) (Cell P X Y w v) a t

theorem forecastD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    {w v a t : Γ → N M} {T : Γ → Real M → Prop}
    (u : Num A w) (l : Num A v) (i : Num A a) (j : Num A t)
    (g : D A.up.up.up.up (fun s => T s.1.1.1.1 (view M s.2))) :
    D A (fun z => forecast P X Y (T z) (w z) (v z) (a z) (t z)) := by
  let b := cellDef p x y u.up.up.up.up l.up.up.up.up (RV.view (V.last _))
  exact ratioD (P:=fun z r => Cell P X Y (w z) (v z) r ∧ T z r)
    (Q:=fun z => Cell P X Y (w z) (v z)) i j (b.and g) b

theorem cell_sub {r s : Real M} (u : k ≤ m)
    {w : N M} (a : Cell P X Y w (Cyl (Y r) m) s) :
    Cell P X Y w (Cyl (Y r) k) s := by
  have e := (agreeCyl a.2.2).mono u
  exact ⟨a.1,a.2.1,(own _ _).transfer (by rwa [Cyl,lo_tab])⟩

end IU222FO.Decode
