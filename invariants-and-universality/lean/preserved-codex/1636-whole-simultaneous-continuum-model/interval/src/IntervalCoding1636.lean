import IntervalFamily1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}

open IU16410.Construct (sep sep_iff sep_df)
namespace TestsAt
variable (c : TestsAt V)

def Excludes (H : V.obj) :=
  ∀ x y z d, V.mem x (c.tuples H) → V.mem y (c.tuples H) →
    V.mem z (c.tuples H) → V.mem d (c.tuples H) →
    c.zero H x y → c.one H y z → c.one H y d → ¬ c.test H x z d

def Seen (H F : V.obj) (α : V.obj → V.obj) :=
  (∀ i, V.mem i V.omegaTwo → V.mem (α i) (c.tuples H)) ∧
  (∀ i j, V.mem j V.omegaTwo → V.mem i j →
    ((¬ V.atPair F i j → c.zero H (α i) (α j)) ∧
     (V.atPair F i j → c.one H (α i) (α j)))) ∧
  ∀ i j k, V.mem k V.omegaTwo → V.mem j k → V.mem i j → Uniform V F i j k →
    c.test H (α i) (α j) (α k)

variable {R' : V.obj → V.obj → V.obj → Prop}

def test2 (R' : V.obj → V.obj → V.obj → Prop) (J H t : V.obj) :=
  V.mem (V.ev J (π₀ V t)) (c.tuples H) ∧ V.mem (V.ev J (π₁ V t)) (c.tuples H) ∧
    R' H (V.ev J (π₀ V t)) (V.ev J (π₁ V t))

def test3 (J H t : V.obj) :=
  c.test H (V.ev J (π₀ V (π₀ V t))) (V.ev J (π₁ V (π₀ V t))) (V.ev J (π₁ V t))

theorem d2test (r : Internal3 V R') (J : V.obj) :
    ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {a b}, DF 𝒞 a → DF 𝒞 b →
      DP 𝒞 (fun z => c.test2 R' J (a z) (b z)) := by
  intro _ _ _ _ m h
  have u := (DF.const _ J).ev (fieldDF V false h)
  have v := (DF.const _ J).ev (fieldDF V true h)
  exact (DP.mem u (c.dom m)).both ((DP.mem v (c.dom m)).both (r m u v))

theorem d3test (J : V.obj) :
    ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {a b}, DF 𝒞 a → DF 𝒞 b →
      DP 𝒞 (fun z => c.test3 J (a z) (b z)) := by
  intro _ _ _ _ m h
  have u := fieldDF V false h
  exact c.d2 m ((DF.const _ J).ev (fieldDF V false u)) ((DF.const _ J).ev (fieldDF V true u))
    ((DF.const _ J).ev (fieldDF V true h))

abbrev square (V : ZFCModel.{0}) := cross V V.omegaTwo V.omegaTwo
abbrev cube (V : ZFCModel.{0}) := cross V (square V) V.omegaTwo

def code (J H : V.obj) :=
  V.ordered (sep V (square V) (c.test2 c.zero J H))
    (V.ordered (sep V (square V) (c.test2 c.one J H)) (sep V (cube V) (c.test3 J H)))

theorem codeDF (J : V.obj) : InternalFn V (c.code J) := by
  intro _ 𝒞 a d
  have q {R' : V.obj → V.obj → V.obj → Prop} (r : Internal3 V R') : DF 𝒞 (fun z => sep V (square V) (c.test2 R' J (a z))) :=
    sep_df (DF.const _ _) (fun z => c.test2 R' J (a z)) (c.d2test r J d.up (DF.here _))
      (fun _ => c.d2test r J (DF.const _ _) (DF.input V))
  exact (q c.d0).ordered ((q c.d1).ordered (sep_df (DF.const _ _) (fun z => c.test3 J (a z))
    (c.d3test J d.up (DF.here _)) (fun _ => c.d3test J (DF.const _ _) (DF.input V))))

theorem horn (h : c.Excludes H) (J : V.obj) : Horn V (c.code J H) := by
  intro x y z d
  simp only [code,R0,R1,S3,arg,res,IU16410.Sets.atPair,π₀_pair,π₁_pair]
  intro p q r t
  have m := ((sep_iff (c.d2test c.d0 J (DF.const _ H) (DF.input V)) _).mp p).2
  have n := ((sep_iff (c.d2test c.d1 J (DF.const _ H) (DF.input V)) _).mp q).2
  have k := ((sep_iff (c.d2test c.d1 J (DF.const _ H) (DF.input V)) _).mp r).2
  have l := ((sep_iff (c.d3test J (DF.const _ H) (DF.input V)) _).mp t).2
  simp only [test2,test3,π₀_pair,π₁_pair] at m n k l
  exact h _ _ _ _ m.1 m.2.1 n.2.1 k.2.1 m.2.2 n.2.2 k.2.2 l

end TestsAt
end Interval
end IU1636.Relative
