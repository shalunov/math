import IU1075Ball
import IU1075Gram
import IU1075Block0
import IU1075Block1
import IU1075Block2
import IU1075Block3
import IU1075Block4
import IU1075Block5
import IU1075Block6
import IU1075Block7

namespace IU1075.Cert
set_option maxHeartbeats 8000000 in
theorem checked (i : Index) : check i.val = true := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116
  · exact row117
  · exact row118
  · exact row119
  · exact row120

theorem check_parts (i : Index) : (allOK i.val 121 = true ∧ isum (gram i.val) 121 = 0) ∧
    isum (excess i.val) 121 = budget i.val := by
  simpa only [check,Bool.and_eq_true,beq_iff_eq] using checked i

theorem row_zero (i : Index) : ∑ j : Index, (gram i.val j.val : ℝ) = 0 := by
  have h := (check_parts i).1.2
  rw [isum_eq] at h
  exact_mod_cast h

theorem total : ∑ i : Index, ∑ j : Index, (excess i.val j.val : ℝ) = 10052709300 := by
  have h : ∑ i : Index, ∑ j : Index, excess i.val j.val = 10052709300 := by
    simp only [←isum_eq]
    have e (i : Index) := (check_parts i).2
    have hh := cap
    rw [isum_eq] at hh
    simp only [e]
    exact hh
  exact_mod_cast h

theorem item (i j : Index) :
    let p := posN i.val j.val
    (p / 121 < 121 ∧ prevN (p/121) (p%121) = 121*i.val+j.val) ∧
      (p = 121*i.val+j.val ∨ echeck i.val j.val (p/121) (p%121) = true) := by
  simpa only [pairOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    using all_eq i.val 121 (check_parts i).1.1 j.val j.isLt

def nextPair (u : Index × Index) : Index × Index :=
  (⟨posN u.1.val u.2.val / 121,(item u.1 u.2).1.1⟩,
    ⟨posN u.1.val u.2.val % 121,Nat.mod_lt _ (by decide)⟩)

theorem next_inj : Function.Injective nextPair := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  have prev (u : Index × Index) :
      prevN (nextPair u).1.val (nextPair u).2.val = 121*u.1.val+u.2.val :=
    (item u.1 u.2).1.2
  have h := prev (i,j)
  rw [e,prev] at h
  change 121*k.val+l.val = 121*i.val+j.val at h
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

noncomputable def perm := Equiv.ofBijective nextPair
  (Finite.injective_iff_bijective.mp next_inj)

theorem word_perm (i j : Index) :
    (word i)⁻¹ * word j = (word (perm (i,j)).1)⁻¹ * word (perm (i,j)).2 := by
  rcases (item i j).2 with h|h
  · have e : perm (i,j) = (i,j) := by
      change nextPair (i,j) = _
      simp only [nextPair,h]
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rw [e]
  exact eq_move i j _ _ h

end IU1075.Cert
