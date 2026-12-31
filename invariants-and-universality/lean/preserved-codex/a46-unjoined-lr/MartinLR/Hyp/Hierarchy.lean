import MartinLR.Hyp.Order
import RR.ModelDescent
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {O H : Γ → Real M} {o U V : Real M}

def lower (o U : Real M) (i : N M) :=
  pack (fun k => Lt o (lo k) i ∧ bit U k = 1)

def question (o x U : Real M) (i : N M) := jump (join x (lower o U i))

def Correct (o x U : Real M) (i : N M) :=
  ∀ n, bit U (cp i n) = bit (question o x U i) n

def Partial (o x U : Real M) (i : N M) :=
  ∀ j, Lt o j i → Correct o x U j

def value (o x : Real M) (i n : N M) :=
  Dom o i ∧ ∃ U, Partial o x U i ∧ bit (question o x U i) n = 1

def columns (o x : Real M) := pack (fun k => value o x (lo k) (hi k))

/-- The output includes the ground oracle. Each genuine column uses
the monograph jump of that oracle joined with all preceding columns. -/
def hierarchy (o x : Real M) := join x (columns o x)

def HYP (x b : Real M) := ∃ o, TLe o x ∧ Well o ∧ TLe b (hierarchy o x)

theorem lowerD (d : RV A O) (q : RV A H) (i : Num A I) :
    RV A (fun z => lower (O z) (H z) (I z)) :=
  let k := Num.norm (V.last A)
  packD (P:=fun z k => Lt (O z) (lo k) (I z) ∧ bit (H z) k = 1)
    ((ltD d.up k.lo i.up).and ((bitD q.up k).eq (Num.const 1)))

theorem lower_iff (o U : Real M) (i k : N M) :
    bit (lower o U i) k = 1 ↔ Lt o (lo k) i ∧ bit U k = 1 :=
  pack_iff (P:=fun k => Lt o (lo k) i ∧ bit U k = 1)
    (fun n => (ltD (RV.const _) n.lo (Num.const _)).and
      ((bitD (RV.const _) n).eq (Num.const 1))) _

theorem questionD (d : RV A O) (a : RV A X) (q : RV A H) (i : Num A I) :
    RV A (fun z => question (O z) (X z) (H z) (I z)) :=
  jumpD (a.join (lowerD d q i))

theorem correctD (d : RV A O) (a : RV A X) (q : RV A H) (i : Num A I) :
    D A (fun z => Correct (O z) (X z) (H z) (I z)) := by
  apply D.allN
  let n := Num.norm (V.last A)
  exact (bitD q.up (i.up.cp n)).eq (bitD (questionD d a q i).up n)

theorem partialD (d : RV A O) (a : RV A X) (q : RV A H) (i : Num A I) :
    D A (fun z => Partial (O z) (X z) (H z) (I z)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (ltD d.up j i.up).imp (correctD d.up a.up q.up j)

theorem valueD (d : RV A O) (a : RV A X) (i : Num A I) (n : Num A J) :
    D A (fun z => value (O z) (X z) (I z) (J z)) := by
  apply D.and (domD d i); apply D.exR
  let q := RV.view (V.last A)
  exact (partialD d.up a.up q i.up).and
    ((bitD (questionD d.up a.up q i.up) n.up).eq (Num.const 1))

theorem columnsD (d : RV A O) (a : RV A X) : RV A (fun z => columns (O z) (X z)) :=
  let k := Num.norm (V.last A)
  packD (P:=fun z k => value (O z) (X z) (lo k) (hi k)) (valueD d.up a.up k.lo k.hi)

theorem hierarchyD (d : RV A O) (a : RV A X) : RV A (fun z => hierarchy (O z) (X z)) :=
  a.join (columnsD d a)

theorem hypD (a : RV A X) (b : RV A Y) : D A (fun z => HYP (X z) (Y z)) := by
  apply D.exR
  let o := RV.view (V.last A)
  exact (D.TLe o a.up).and ((wellD o).and (D.TLe b.up (hierarchyD o a.up)))

theorem columns_iff (o x : Real M) (k : N M) :
    bit (columns o x) k = 1 ↔ value o x (lo k) (hi k) :=
  pack_iff (P:=fun k => value o x (lo k) (hi k))
    (fun n => valueD (RV.const _) (RV.const _) n.lo n.hi) _

theorem lower_eq (a : ∀ j, Lt o j i → ∀ n, bit U (cp j n) = bit V (cp j n)) :
    lower o U i = lower o V i := by
  apply bit_ext
  intro n
  rw [lower_iff,lower_iff]
  apply and_congr_right
  intro p
  have v := a _ p (hi n)
  rw [RR.Internal.Listing.Lottery.Shift.full_pair] at v
  rw [v]

theorem partial_eq (h : Well o) (a : Partial o x U i) (b : Partial o x V i) :
    lower o U i = lower o V i := by
  apply lower_eq
  apply h.ind (P:=fun j => Lt o j i → ∀ n, bit U (cp j n) = bit V (cp j n)) _ _ |> fun p =>
    fun j k => p j (h.1.1 _ _ k).1 k
  · intro Γ A I j
    apply D.imp (ltD (RV.const _) j (Num.const _)); apply D.allN
    let t := j.up.cp (Num.norm (IU823FO.V.last A))
    exact (bitD (RV.const _) t).eq (bitD (RV.const _) t)
  intro j _ ih l n
  have e : lower o U j = lower o V j :=
    lower_eq fun k q => ih k q (h.1.2.2.1 k j i q l)
  rw [a j l n,b j l n,question,question,e]

theorem correct (h : Well o) (x : Real M) : ∀ i, Dom o i → Correct o x (columns o x) i := by
  apply h.ind (P:=Correct o x (columns o x))
    (fun i => correctD (RV.const _) (RV.const _) (RV.const _) i)
  intro i d ih n
  apply same_bit
  rw [columns_iff,lo_cp,hi_cp]
  refine ⟨?_,fun p => ⟨d,columns o x,ih,p⟩⟩
  rintro ⟨_,U,g,p⟩
  rw [question,← partial_eq h g (show Partial o x (columns o x) i from ih)]
  exact p

theorem absent (a : ¬Dom o i) (x : Real M) (n : N M) :
    bit (columns o x) (cp i n) ≠ 1 := by
  rw [Ne,columns_iff,lo_cp,hi_cp]
  exact fun h => a h.1

theorem base_le (o x : Real M) : TLe x (hierarchy o x) := join_l _ _

end MartinLR.Hyp
