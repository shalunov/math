module

public import Minkowski50.Recurrence
public import Mathlib.Tactic.IntervalCases
public import Minkowski50.Check02
public import Minkowski50.Check03
public import Minkowski50.Check04
public import Minkowski50.Check05
public import Minkowski50.Check06
public import Minkowski50.Check07
public import Minkowski50.Check08
public import Minkowski50.Check09
public import Minkowski50.Check10
public import Minkowski50.Check11
public import Minkowski50.Check12
public import Minkowski50.Check13
public import Minkowski50.Check14
public import Minkowski50.Check15
public import Minkowski50.Check16
public import Minkowski50.Check17
public import Minkowski50.Check18
public import Minkowski50.Check19
public import Minkowski50.Check20
public import Minkowski50.Check21
public import Minkowski50.Check22
public import Minkowski50.Check23
public import Minkowski50.Check24
public import Minkowski50.Check25
public import Minkowski50.Check26
public import Minkowski50.Check27
public import Minkowski50.Check28
public import Minkowski50.Check29
public import Minkowski50.Check30
public import Minkowski50.Check31
public import Minkowski50.Check32
public import Minkowski50.Check33
public import Minkowski50.Check34
public import Minkowski50.Check35
public import Minkowski50.Check36
public import Minkowski50.Check37
public import Minkowski50.Check38
public import Minkowski50.Check39
public import Minkowski50.Check40
public import Minkowski50.Check41
public import Minkowski50.Check42
public import Minkowski50.Check43
public import Minkowski50.Check44
public import Minkowski50.Check45
public import Minkowski50.Check46
public import Minkowski50.Check47
public import Minkowski50.Check48
public import Minkowski50.Check49
public import Minkowski50.Check50

@[expose] public section

namespace Inhomogeneous.Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 0

def cards : ℕ → Card
 | 2 => card2
 | 3 => card3
 | 4 => card4
 | 5 => card5
 | 6 => card6
 | 7 => card7
 | 8 => card8
 | 9 => card9
 | 10 => card10
 | 11 => card11
 | 12 => card12
 | 13 => card13
 | 14 => card14
 | 15 => card15
 | 16 => card16
 | 17 => card17
 | 18 => card18
 | 19 => card19
 | 20 => card20
 | 21 => card21
 | 22 => card22
 | 23 => card23
 | 24 => card24
 | 25 => card25
 | 26 => card26
 | 27 => card27
 | 28 => card28
 | 29 => card29
 | 30 => card30
 | 31 => card31
 | 32 => card32
 | 33 => card33
 | 34 => card34
 | 35 => card35
 | 36 => card36
 | 37 => card37
 | 38 => card38
 | 39 => card39
 | 40 => card40
 | 41 => card41
 | 42 => card42
 | 43 => card43
 | 44 => card44
 | 45 => card45
 | 46 => card46
 | 47 => card47
 | 48 => card48
 | 49 => card49
 | 50 => card50
 | _ => card2

theorem certificate50 : Register profiles cards := by
  constructor
  · intro x hx
    simp only [profiles,row1,List.mem_singleton] at hx
    subst x
    norm_num [grad,H]
  · intro d hd hd'
    interval_cases d
    · exact card2_ok
    · exact card3_ok
    · exact card4_ok
    · exact card5_ok
    · exact card6_ok
    · exact card7_ok
    · exact card8_ok
    · exact card9_ok
    · exact card10_ok
    · exact card11_ok
    · exact card12_ok
    · exact card13_ok
    · exact card14_ok
    · exact card15_ok
    · exact card16_ok
    · exact card17_ok
    · exact card18_ok
    · exact card19_ok
    · exact card20_ok
    · exact card21_ok
    · exact card22_ok
    · exact card23_ok
    · exact card24_ok
    · exact card25_ok
    · exact card26_ok
    · exact card27_ok
    · exact card28_ok
    · exact card29_ok
    · exact card30_ok
    · exact card31_ok
    · exact card32_ok
    · exact card33_ok
    · exact card34_ok
    · exact card35_ok
    · exact card36_ok
    · exact card37_ok
    · exact card38_ok
    · exact card39_ok
    · exact card40_ok
    · exact card41_ok
    · exact card42_ok
    · exact card43_ok
    · exact card44_ok
    · exact card45_ok
    · exact card46_ok
    · exact card47_ok
    · exact card48_ok
    · exact card49_ok
    · exact card50_ok

theorem moment_bound50 {E : Cases} (g : Geometry E) (s : Spectral E cards)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ 50) : Basic E d :=
  (exact_of_geometry g s certificate50 hd hd').basic

end Inhomogeneous.Cert
