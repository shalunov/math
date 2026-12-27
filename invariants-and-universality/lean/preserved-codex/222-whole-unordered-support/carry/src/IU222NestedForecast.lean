import IU222TestedBayes
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z : Real M → Real M} {T : N M → Real M → Prop}

/-- A strict lower limit test. A second rational separates the requested
threshold from the eventual lower bounds. This definition is meaningful
on every observation, before any convergence theorem. -/
def EventuallyAbove (P : Real M → Prop) (X Y : Real M → Real M)
    (T : N M → Real M → Prop) (i w a b : N M) (y : Real M) :=
  ∃ c d m, weighted a d < weighted b c ∧ ∀ l, m ≤ l →
    forecast P X Y (T i) w (Cyl y l) c d

theorem forecastAtD (p : Region M P) (x : SignalD M X) (v : SignalD M Y)
    (f : ChoiceDef M T) {i w l a b : Γ → N M} {y : Γ → Real M}
    (z : Num A i) (u : Num A w) (m : Num A l) (s : Num A a) (t : Num A b) (q : RV A y) :
    D A (fun g => forecast P X Y (T (i g)) (w g) (Cyl (y g) (l g)) (a g) (b g)) :=
  forecastD p x v (T:=fun g => T (i g)) u (cylD q m) s t
    (f z.up.up.up.up (RV.view (V.last _)))

theorem aboveD (p : Region M P) (x : SignalD M X) (v : SignalD M Y)
    (f : ChoiceDef M T) {i w a b : Γ → N M} {y : Γ → Real M}
    (z : Num A i) (u : Num A w) (s : Num A a) (t : Num A b) (q : RV A y) :
    D A (fun g => EventuallyAbove P X Y T (i g) (w g) (a g) (b g) (y g)) := by
  apply D.exN; apply D.exN; apply D.exN
  let c := (Num.norm (V.last A)).up.up
  let d := (Num.norm (V.last A.up)).up
  let m := Num.norm (V.last A.up.up)
  let l := Num.norm (V.last A.up.up.up)
  exact ((weightedD s.up.up.up d).lt (weightedD t.up.up.up c)).and
    (D.allN ((m.up.le l).imp (forecastAtD p x v f z.up.up.up.up u.up.up.up.up
      l c.up d.up q.up.up.up.up)))

def forecastKey (i w a b : N M) := cp (cp i w) (cp a b)
def layer (P : Real M → Prop) (X Y : Real M → Real M)
    (T : N M → Real M → Prop) (t : N M) (y : Real M) :=
  let q := lo t
  let z := lo (hi t)
  let l := hi (hi t)
  let c := lo (lo z)
  let d := hi (lo z)
  weighted (lo (hi q)) d < weighted (hi (hi q)) c ∧
    (hi z ≤ l → forecast P X Y (T (lo (lo q))) (hi (lo q)) (Cyl y l) c d)

theorem layerD (p : Region M P) (x : SignalD M X) (v : SignalD M Y)
    (f : ChoiceDef M T) : ChoiceDef M (layer P X Y T) := by
  intro Γ A t y a u
  let q := a.lo
  let z := a.hi.lo
  let l := a.hi.hi
  exact ((weightedD q.hi.lo z.lo.hi).lt (weightedD q.hi.hi z.lo.lo)).and
    ((z.hi.le l).imp (forecastAtD p x v f q.lo.lo q.lo.hi l z.lo.lo z.lo.hi u))

theorem layer_local (P : Real M → Prop) (X Y : Real M → Real M)
    (T : N M → Real M → Prop) (t : N M) : Local (hi (hi t)) (layer P X Y T t) := by
  intro r s e
  simp only [layer,cyl_eq e,imp_self]

theorem lower_bank (p : Region M P) (x : SignalD M X) (v : SignalD M Y)
    (f : ChoiceDef M T) :
    ∃ H, ∃ U : Real M, Borel H U ∧
      (∀ t y, OpenAt U t y ↔ layer P X Y T t y) ∧
      ∀ y i w a b, bit (value H y) (forecastKey i w a b) = 1 ↔
        EventuallyAbove P X Y T i w a b y := by
  obtain ⟨U,e⟩ := open_code (layerD p x v f) (fun t => (layer_local _ _ _ _ t).overt)
  obtain ⟨H,h⟩ := graph_of_code U
  refine ⟨H,U,h,e,fun y i w a b => ?_⟩
  obtain ⟨z,l⟩ := h.2.1 y
  rw [value_eq h l,((read_rel h.1).mp l) _]
  simp only [e,layer,forecastKey,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,u⟩
    exact ⟨lo (lo t),hi (lo t),hi t,(u 0).1,fun k => (u k).2⟩
  rintro ⟨c,d,m,u,q⟩
  exact ⟨cp (cp c d) m,by simp only [lo_cp,hi_cp]; exact fun k => ⟨u,q k⟩⟩

def digitQuery (b d j u : N M) := cp (cp b d) (cp j u)
def digitTest (X : Real M → Real M) (t : N M) :=
  Digit X (lo (lo t)) (hi (lo t)) (lo (hi t)) (hi (hi t))

theorem digitTests (x : SignalD M X) : ChoiceDef M (digitTest X) :=
  fun i r => digitDef x i.lo.lo i.lo.hi i.hi.lo i.hi.hi r

theorem indexTests (h : ChangeData P X Y Z) : ChoiceDef M (Indexed Y Z) :=
  fun i r => (h.indexD r).eq i

/-- Actual clopen cell probabilities and Borel lower limits, encoded on
the observation variable. The two reads share the original sample law. -/
theorem digit_index_banks (h : ChangeData P X Y Z) :
    ∃ H L, ∃ B C : Real M, Borel H B ∧ Borel L C ∧
      (∀ y b d j u w a t, bit (value H y) (forecastKey (digitQuery b d j u) w a t) = 1 ↔
        EventuallyAbove P X Y (digitTest X) (digitQuery b d j u) w a t y) ∧
      (∀ y c w a t, bit (value L y) (forecastKey c w a t) = 1 ↔
        EventuallyAbove P X Y (Indexed Y Z) c w a t y) := by
  obtain ⟨H,B,l,_,g⟩ := lower_bank h.domain h.input h.left (digitTests h.input)
  obtain ⟨L,C,p,_,q⟩ := lower_bank h.domain h.input h.left (indexTests h)
  exact ⟨H,L,B,C,l,p,fun y b d j u => g y (digitQuery b d j u),q⟩

end IU222FO.Decode
