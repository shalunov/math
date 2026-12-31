import MartinLR.Hyp.Selection
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

/-- Real comprehension for internal families. -/
def pack (P : N M → Prop) := tape (fun i => if P i then 1 else 0)

theorem packD {P : Γ → N M → Prop} (h : Family A P) :
    RV A (fun z => pack (P z)) :=
  FnV.tape (Num.cond h (Num.const _) (Num.const _))

theorem pack_iff {P : N M → Prop} (d : LocalPred M P) (i : N M) :
    bit (pack P) i = 1 ↔ P i := by
  have h : Inside (fun j => if P j then (1 : N M) else 0) :=
    graph_exists (Num.cond (d (Num.norm (V.root M))) (Num.const _) (Num.const _))
  rw [pack,h.bit_tape]
  by_cases p : P i <;> simp [p,Ne.symm nz]

theorem bit_ext {r s : Real M} (q : ∀ i, bit r i = 1 ↔ bit s i = 1) : r = s :=
  Real.by_mem (fun i => bit_one.symm.trans ((q i).trans bit_one))

theorem same_bit {r s : Real M} (q : bit r i = 1 ↔ bit s j = 1) :
    bit r i = bit s j := by
  unfold bit at *
  split at q <;> split at q <;> simp_all [Ne.symm nz]

def Dom (o : Real M) (i : N M) := bit o (cp 0 i) = 1
def Lt (o : Real M) (i j : N M) := bit o (cp (S i) j) = 1

theorem domD (h : RV A X) (i : Num A I) : D A (fun z => Dom (X z) (I z)) :=
  (bitD h ((Num.const 0).cp i)).eq (Num.const 1)

theorem ltD (h : RV A X) (i : Num A I) (j : Num A J) :
    D A (fun z => Lt (X z) (I z) (J z)) :=
  (bitD h (i.s.cp j)).eq (Num.const 1)

def Linear (o : Real M) :=
  (∀ i j, Lt o i j → Dom o i ∧ Dom o j) ∧
  (∀ i, ¬Lt o i i) ∧ (∀ i j k, Lt o i j → Lt o j k → Lt o i k) ∧
  (∀ i j, Dom o i → Dom o j → i ≠ j → Lt o i j ∨ Lt o j i)

/-- The subsets in the well-foundedness clause range over model reals. -/
def Well (o : Real M) :=
  Linear o ∧ ∀ r : Real M, (∃ i, Dom o i ∧ bit r i = 1) →
    ∃ i, Dom o i ∧ bit r i = 1 ∧ ∀ j, Lt o j i → bit r j ≠ 1

def Full (o : Real M) := Well o ∧ (∀ i, Dom o i) ∧ ∀ i, ¬Lt o i 0

theorem linearD (h : RV A X) : D A (fun z => Linear (X z)) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  let k := Num.norm (V.last A.up.up)
  have a := ltD h.up.up i.up j
  apply D.and
  · apply D.allN; apply D.allN
    exact a.imp ((domD h.up.up i.up).and (domD h.up.up j))
  apply D.and
  · apply D.allN; exact (ltD h.up i i).neg
  apply D.and
  · apply D.allN; apply D.allN; apply D.allN
    exact a.up.imp ((ltD h.up.up.up j.up k).imp (ltD h.up.up.up i.up.up k))
  apply D.allN; apply D.allN
  exact (domD h.up.up i.up).imp ((domD h.up.up j).imp
    ((i.up.eq j).neg.imp (a.or (ltD h.up.up j i.up))))

theorem wellD (h : RV A X) : D A (fun z => Well (X z)) := by
  apply D.and (linearD h)
  apply D.allR
  let r := RV.view (V.last A)
  let i := Num.norm (V.last A.up)
  let j := Num.norm (V.last A.up.up)
  let a := domD h.up.up i
  let b := (bitD r.up i).eq (Num.const 1)
  apply D.imp
  · apply D.exN; exact a.and b
  apply D.exN; apply D.and a; apply D.and b; apply D.allN
  exact (ltD h.up.up.up j i.up).imp ((bitD r.up.up j).eq (Num.const 1)).neg

variable {o : Real M}

theorem Well.least (h : Well o) {P : N M → Prop} (d : LocalPred M P)
    (u : ∃ i, Dom o i ∧ P i) :
    ∃ i, Dom o i ∧ P i ∧ ∀ j, Lt o j i → ¬ P j := by
  obtain ⟨i,l,p⟩ := u
  obtain ⟨k,g,r,v⟩ := h.2 (pack P) ⟨i,l,(pack_iff d i).mpr p⟩
  exact ⟨k,g,(pack_iff d k).mp r,fun j t q => v j t ((pack_iff d j).mpr q)⟩

theorem Well.ind (h : Well o) {P : N M → Prop} (d : LocalPred M P)
    (step : ∀ i, Dom o i → (∀ j, Lt o j i → P j) → P i) (i) (a : Dom o i) :
    P i := by
  apply Classical.byContradiction
  intro t
  obtain ⟨k,g,r,v⟩ := h.least (P:=fun j => ¬P j) (fun l => (d l).neg) ⟨i,a,t⟩
  exact r (step k g (fun j u => not_not.mp (v j u)))

theorem Well.noBranch (h : Well o) (hf : Inside f) (a : Dom o (f 0))
    (b : ∀ n, Lt o (f (S n)) (f n)) : False := by
  have d : LocalPred M (fun i => ∃ j, f j = i) := by
    intro Γ A I i
    apply D.exN
    exact ((FnV.fixed hf).call (Num.norm (V.last A))).eq i.up
  obtain ⟨_,_,⟨n,rfl⟩,u⟩ := h.least (P:=fun i => ∃ j, f j = i) d ⟨_,a,0,rfl⟩
  exact u _ (b n) ⟨_,rfl⟩

def relation (P : N M → N M → Prop) :=
  pack (fun k => lo k = 0 ∨ P (pred (lo k)) (hi k))

def RelD (M : Model.{u}) (P : N M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J : Γ → N M}, Num A I → Num A J →
    D A (fun z => P (I z) (J z))

variable {P : N M → N M → Prop}
theorem rel_test (d : RelD M P) :
    LocalPred M (fun k => lo k = 0 ∨ P (pred (lo k)) (hi k)) :=
  fun h => (h.lo.eq (Num.const _)).or (d h.lo.pred h.hi)

theorem rel_dom (d : RelD M P) (i : N M) : Dom (relation P) i :=
  (pack_iff (rel_test d) _).mpr (.inl (lo_cp _ _))

theorem rel_lt (d : RelD M P) (i j : N M) : Lt (relation P) i j ↔ P i j := by
  rw [Lt,relation,pack_iff (rel_test d)]
  simp only [lo_cp,hi_cp,pred_s,sn,false_or]

end MartinLR.Hyp
