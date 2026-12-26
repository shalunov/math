import IU1075Spectral
import IU1075Cert

/-! Verify the 121 words as actual matrices, in the recovered order. -/
namespace IU1075.Cert
open Source Elementary Spectral
abbrev Index := Fin 121
def code (i : Nat) : Nat := read 8 0x8f8b8a89888786827f7e7d7c7b7a77767571706f6e6d6c6b6a686564636261605f5e5d5c5b57565554535251504e4b4a4948474645444342413d3c3b3a393837363431302f2e2d2c2b2a292827232221201f1e1d1c1a17161514131211100f0e0d0b0a09080706050403020000000000000000000000000000 i
def first (i : Nat) : Fin 12 := ⟨(code i / 12) % 12,Nat.mod_lt _ (by decide)⟩
def last (i : Nat) : Fin 12 := ⟨code i % 12,Nat.mod_lt _ (by decide)⟩
def single (i : Nat) : Fin 12 := ⟨(i-1) % 12,Nat.mod_lt _ (by decide)⟩

def word (i : Index) : SL :=
  if i.val = 0 then 1 else if i.val ≤ 12 then generators (single i.val)
  else generators (first i.val) * generators (last i.val)

def back (i : Index) : SL :=
  if i.val = 0 then 1 else if i.val ≤ 12 then generators (opp (single i.val))
  else generators (opp (last i.val)) * generators (opp (first i.val))

theorem back_eq (i : Index) : back i = (word i)⁻¹ := by
  unfold back word
  split <;> simp [inverse,mul_inv_rev,apply_ite Inv.inv]

def col (i : Fin 12) : Index := ⟨i.val+1,by omega⟩
theorem col_word (i : Fin 12) : word (col i) = generators i := by
  have h : i.val+1 ≤ 12 := by omega
  have e : single (i.val+1) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp [col,word,h,e]

def atPos (i : Index) (r c : Idx) : Bool :=
  ((word i).val r c == ent (matRow i.val) r.val c.val) &&
  ((back i).val r c == ent (invRow i.val) r.val c.val)

def verifyIndex (i : Index) : Bool :=
  (List.finRange 3).all fun r => (List.finRange 3).all fun c => atPos i r c

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem v0 : verifyIndex 0 = true := by decide +kernel
theorem v1 : verifyIndex 1 = true := by decide +kernel
theorem v2 : verifyIndex 2 = true := by decide +kernel
theorem v3 : verifyIndex 3 = true := by decide +kernel
theorem v4 : verifyIndex 4 = true := by decide +kernel
theorem v5 : verifyIndex 5 = true := by decide +kernel
theorem v6 : verifyIndex 6 = true := by decide +kernel
theorem v7 : verifyIndex 7 = true := by decide +kernel
theorem v8 : verifyIndex 8 = true := by decide +kernel
theorem v9 : verifyIndex 9 = true := by decide +kernel
theorem v10 : verifyIndex 10 = true := by decide +kernel
theorem v11 : verifyIndex 11 = true := by decide +kernel
theorem v12 : verifyIndex 12 = true := by decide +kernel
theorem v13 : verifyIndex 13 = true := by decide +kernel
theorem v14 : verifyIndex 14 = true := by decide +kernel
theorem v15 : verifyIndex 15 = true := by decide +kernel
theorem v16 : verifyIndex 16 = true := by decide +kernel
theorem v17 : verifyIndex 17 = true := by decide +kernel
theorem v18 : verifyIndex 18 = true := by decide +kernel
theorem v19 : verifyIndex 19 = true := by decide +kernel
theorem v20 : verifyIndex 20 = true := by decide +kernel
theorem v21 : verifyIndex 21 = true := by decide +kernel
theorem v22 : verifyIndex 22 = true := by decide +kernel
theorem v23 : verifyIndex 23 = true := by decide +kernel
theorem v24 : verifyIndex 24 = true := by decide +kernel
theorem v25 : verifyIndex 25 = true := by decide +kernel
theorem v26 : verifyIndex 26 = true := by decide +kernel
theorem v27 : verifyIndex 27 = true := by decide +kernel
theorem v28 : verifyIndex 28 = true := by decide +kernel
theorem v29 : verifyIndex 29 = true := by decide +kernel
theorem v30 : verifyIndex 30 = true := by decide +kernel
theorem v31 : verifyIndex 31 = true := by decide +kernel
theorem v32 : verifyIndex 32 = true := by decide +kernel
theorem v33 : verifyIndex 33 = true := by decide +kernel
theorem v34 : verifyIndex 34 = true := by decide +kernel
theorem v35 : verifyIndex 35 = true := by decide +kernel
theorem v36 : verifyIndex 36 = true := by decide +kernel
theorem v37 : verifyIndex 37 = true := by decide +kernel
theorem v38 : verifyIndex 38 = true := by decide +kernel
theorem v39 : verifyIndex 39 = true := by decide +kernel
theorem v40 : verifyIndex 40 = true := by decide +kernel
theorem v41 : verifyIndex 41 = true := by decide +kernel
theorem v42 : verifyIndex 42 = true := by decide +kernel
theorem v43 : verifyIndex 43 = true := by decide +kernel
theorem v44 : verifyIndex 44 = true := by decide +kernel
theorem v45 : verifyIndex 45 = true := by decide +kernel
theorem v46 : verifyIndex 46 = true := by decide +kernel
theorem v47 : verifyIndex 47 = true := by decide +kernel
theorem v48 : verifyIndex 48 = true := by decide +kernel
theorem v49 : verifyIndex 49 = true := by decide +kernel
theorem v50 : verifyIndex 50 = true := by decide +kernel
theorem v51 : verifyIndex 51 = true := by decide +kernel
theorem v52 : verifyIndex 52 = true := by decide +kernel
theorem v53 : verifyIndex 53 = true := by decide +kernel
theorem v54 : verifyIndex 54 = true := by decide +kernel
theorem v55 : verifyIndex 55 = true := by decide +kernel
theorem v56 : verifyIndex 56 = true := by decide +kernel
theorem v57 : verifyIndex 57 = true := by decide +kernel
theorem v58 : verifyIndex 58 = true := by decide +kernel
theorem v59 : verifyIndex 59 = true := by decide +kernel
theorem v60 : verifyIndex 60 = true := by decide +kernel
theorem v61 : verifyIndex 61 = true := by decide +kernel
theorem v62 : verifyIndex 62 = true := by decide +kernel
theorem v63 : verifyIndex 63 = true := by decide +kernel
theorem v64 : verifyIndex 64 = true := by decide +kernel
theorem v65 : verifyIndex 65 = true := by decide +kernel
theorem v66 : verifyIndex 66 = true := by decide +kernel
theorem v67 : verifyIndex 67 = true := by decide +kernel
theorem v68 : verifyIndex 68 = true := by decide +kernel
theorem v69 : verifyIndex 69 = true := by decide +kernel
theorem v70 : verifyIndex 70 = true := by decide +kernel
theorem v71 : verifyIndex 71 = true := by decide +kernel
theorem v72 : verifyIndex 72 = true := by decide +kernel
theorem v73 : verifyIndex 73 = true := by decide +kernel
theorem v74 : verifyIndex 74 = true := by decide +kernel
theorem v75 : verifyIndex 75 = true := by decide +kernel
theorem v76 : verifyIndex 76 = true := by decide +kernel
theorem v77 : verifyIndex 77 = true := by decide +kernel
theorem v78 : verifyIndex 78 = true := by decide +kernel
theorem v79 : verifyIndex 79 = true := by decide +kernel
theorem v80 : verifyIndex 80 = true := by decide +kernel
theorem v81 : verifyIndex 81 = true := by decide +kernel
theorem v82 : verifyIndex 82 = true := by decide +kernel
theorem v83 : verifyIndex 83 = true := by decide +kernel
theorem v84 : verifyIndex 84 = true := by decide +kernel
theorem v85 : verifyIndex 85 = true := by decide +kernel
theorem v86 : verifyIndex 86 = true := by decide +kernel
theorem v87 : verifyIndex 87 = true := by decide +kernel
theorem v88 : verifyIndex 88 = true := by decide +kernel
theorem v89 : verifyIndex 89 = true := by decide +kernel
theorem v90 : verifyIndex 90 = true := by decide +kernel
theorem v91 : verifyIndex 91 = true := by decide +kernel
theorem v92 : verifyIndex 92 = true := by decide +kernel
theorem v93 : verifyIndex 93 = true := by decide +kernel
theorem v94 : verifyIndex 94 = true := by decide +kernel
theorem v95 : verifyIndex 95 = true := by decide +kernel
theorem v96 : verifyIndex 96 = true := by decide +kernel
theorem v97 : verifyIndex 97 = true := by decide +kernel
theorem v98 : verifyIndex 98 = true := by decide +kernel
theorem v99 : verifyIndex 99 = true := by decide +kernel
theorem v100 : verifyIndex 100 = true := by decide +kernel
theorem v101 : verifyIndex 101 = true := by decide +kernel
theorem v102 : verifyIndex 102 = true := by decide +kernel
theorem v103 : verifyIndex 103 = true := by decide +kernel
theorem v104 : verifyIndex 104 = true := by decide +kernel
theorem v105 : verifyIndex 105 = true := by decide +kernel
theorem v106 : verifyIndex 106 = true := by decide +kernel
theorem v107 : verifyIndex 107 = true := by decide +kernel
theorem v108 : verifyIndex 108 = true := by decide +kernel
theorem v109 : verifyIndex 109 = true := by decide +kernel
theorem v110 : verifyIndex 110 = true := by decide +kernel
theorem v111 : verifyIndex 111 = true := by decide +kernel
theorem v112 : verifyIndex 112 = true := by decide +kernel
theorem v113 : verifyIndex 113 = true := by decide +kernel
theorem v114 : verifyIndex 114 = true := by decide +kernel
theorem v115 : verifyIndex 115 = true := by decide +kernel
theorem v116 : verifyIndex 116 = true := by decide +kernel
theorem v117 : verifyIndex 117 = true := by decide +kernel
theorem v118 : verifyIndex 118 = true := by decide +kernel
theorem v119 : verifyIndex 119 = true := by decide +kernel
theorem v120 : verifyIndex 120 = true := by decide +kernel

theorem allTables (i : Index) : verifyIndex i = true := by
  fin_cases i
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · exact v4
  · exact v5
  · exact v6
  · exact v7
  · exact v8
  · exact v9
  · exact v10
  · exact v11
  · exact v12
  · exact v13
  · exact v14
  · exact v15
  · exact v16
  · exact v17
  · exact v18
  · exact v19
  · exact v20
  · exact v21
  · exact v22
  · exact v23
  · exact v24
  · exact v25
  · exact v26
  · exact v27
  · exact v28
  · exact v29
  · exact v30
  · exact v31
  · exact v32
  · exact v33
  · exact v34
  · exact v35
  · exact v36
  · exact v37
  · exact v38
  · exact v39
  · exact v40
  · exact v41
  · exact v42
  · exact v43
  · exact v44
  · exact v45
  · exact v46
  · exact v47
  · exact v48
  · exact v49
  · exact v50
  · exact v51
  · exact v52
  · exact v53
  · exact v54
  · exact v55
  · exact v56
  · exact v57
  · exact v58
  · exact v59
  · exact v60
  · exact v61
  · exact v62
  · exact v63
  · exact v64
  · exact v65
  · exact v66
  · exact v67
  · exact v68
  · exact v69
  · exact v70
  · exact v71
  · exact v72
  · exact v73
  · exact v74
  · exact v75
  · exact v76
  · exact v77
  · exact v78
  · exact v79
  · exact v80
  · exact v81
  · exact v82
  · exact v83
  · exact v84
  · exact v85
  · exact v86
  · exact v87
  · exact v88
  · exact v89
  · exact v90
  · exact v91
  · exact v92
  · exact v93
  · exact v94
  · exact v95
  · exact v96
  · exact v97
  · exact v98
  · exact v99
  · exact v100
  · exact v101
  · exact v102
  · exact v103
  · exact v104
  · exact v105
  · exact v106
  · exact v107
  · exact v108
  · exact v109
  · exact v110
  · exact v111
  · exact v112
  · exact v113
  · exact v114
  · exact v115
  · exact v116
  · exact v117
  · exact v118
  · exact v119
  · exact v120

theorem table (i : Index) (r c : Idx) :
    (word i).val r c = ent (matRow i.val) r.val c.val ∧
      (back i).val r c = ent (invRow i.val) r.val c.val := by
  have hi := allTables i
  simp only [verifyIndex,List.all_eq_true] at hi
  simpa only [atPos,Bool.and_eq_true,beq_iff_eq] using hi r (by simp) c (by simp)

theorem mul_entry (i j : Index) (r c : Idx) :
    ((word i)⁻¹ * word j).val r c = entry i.val j.val r.val c.val := by
  rw [← back_eq,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_three]
  simp only [(table _ _ _).1,(table _ _ _).2]
  rfl

theorem eq_move (i j k l : Index) (h : echeck i.val j.val k.val l.val = true) :
    (word i)⁻¹ * word j = (word k)⁻¹ * word l := by
  simp only [echeck,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h00,h01⟩,h02⟩,h10⟩,h11⟩,h12⟩,h20⟩,h21⟩,h22⟩
  apply Matrix.SpecialLinearGroup.ext
  intro r c
  rw [mul_entry,mul_entry]
  fin_cases r <;> fin_cases c <;> assumption

end IU1075.Cert
