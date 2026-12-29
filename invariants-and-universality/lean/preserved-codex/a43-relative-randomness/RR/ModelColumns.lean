import RR.ModelPulledBudget

/-! Reserve column zero for the selector, then read only the chosen
position in column n+1. The map of query words is computable without
the source. Earlier output bits survive any change in column n+1. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i : Γ → N M}
variable {B X Y R r s D E H : Real M} {g a : Real M → Real M} {p q : Op M} {j k : N M}

def column (r : Real M) (i : N M) := tape (fun k => bit r (cp i k))

theorem columnD (u : RV A x) (v : Num A i) : RV A (fun z => column (x z) (i z)) :=
  FnV.tape (t:=fun z k => bit (x z) (cp (i z) k))
    (bitD u.up (v.up.cp (Num.norm (V.last A))))

theorem column_bit (r : Real M) (i k : N M) :
    bit (column r i) k = bit r (cp i k) := by
  have g := (Computes.self (bitIn r)).ap ((kon i).pair ident)
  rw [column,g.1.bit_tape,bit_bool]

def focusIndex (i : N M) :=
  let t := lo (div2 i)
  if hi (div2 i) = 0 then i else S (ev (cp (cp 0 (lo t)) (hi t)))

theorem focusPC : Computes (Null M) (focusIndex (M:=M)) := by
  have d := compDiv (Null M)
  have t := ((kon 0).pair d.left.left).pair d.left.right
  exact d.right.ifz ident (t.add t).succ

theorem focus_bit (R r : Real M) (i : N M) :
    bit (data R r) (focusIndex i) = 1 ↔ bit (data R (column r 0)) i = 1 := by
  rcases parity i with ⟨j,rfl|rfl⟩
  · simp only [focusIndex,div_even,hi_cp,ite_true]
    rw [ev,data,data,(join_spec _ _ _).1,(join_spec _ _ _).1]
  simp only [focusIndex,div_odd,hi_cp,lo_cp,ite_eq_right nz]
  simp only [data,ev,(join_spec R _ _).2,graph_spec,lo_cp,hi_cp,column_bit]

def focus (p : Op M) : Op M where
  live := p.live
  need i := tab (lo (p.need i)) (fun j => focusIndex (look (p.need i) j))
  test := p.test
  asks := Computes.tab (r:=fun i j => focusIndex (look (p.need i) j)) p.asks.left
    (focusPC.ap ((p.asks.ap ident.left).look ident.right))

theorem focus_hits (p : Op M) (R r : Real M) (i : N M) :
    Hits (focus p) (data R r) i ↔ Hits p (data R (column r 0)) i := by
  apply exists_congr
  intro w
  let t := p.need (cp i w)
  have d : Inside (fun j => focusIndex (look t j)) := (focusPC.ap ((kon t).look ident)).1
  simp only [Fires,focus,Shows,lo_tab]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro h
  rw [look_tab d h,focus_bit]

theorem focus_single (p : Op M) (R r : Real M) :
    Single (focus p) R r ↔ Single p R (column r 0) := by
  simp only [Single,focus_hits]

theorem focus_index (p : Op M) (R r : Real M) (n : N M) :
    indexAt (focus p) R r n = indexAt p R (column r 0) n := by
  simp only [indexAt,focus_hits]

theorem focus_selected (p : Op M) (R r : Real M) (n : N M) :
    bit (selected (focus p) R r) n =
      bit (column r (S n)) (indexAt p R (column r 0) n) := by
  rw [selected_bit,focus_index,column_bit]

theorem prior_agree (p : Op M) (R : Real M) (n : N M)
    (t : column r 0 = column s 0) (w : ∀ j, j < n → column r (S j) = column s (S j)) :
    Agree (selected (focus p) R r) (selected (focus p) R s) n := by
  intro j l
  rw [focus_selected,focus_selected,t,w j l]

/-- Replace exactly one tape, using cp injectivity alone. -/
def splice (r w : Real M) (i : N M) :=
  tape (fun z => if lo z = i then bit w (hi z) else bit r z)

theorem splice_bit (r w : Real M) (i z : N M) :
    bit (splice r w i) z = if lo z = i then bit w (hi z) else bit r z := by
  let t := Num.norm (V.root M)
  have d : Inside (fun j => if lo j = i then bit w (hi j) else bit r j) :=
    graph_exists (Num.cond (t.lo.eq (Num.const i)) (bitD (RV.const w) t.hi) (bitD (RV.const r) t))
  rw [splice,d.bit_tape]
  split <;> exact bit_bool _ _

theorem splice_same (r w : Real M) (i : N M) : column (splice r w i) i = w := by
  apply Real.by_bit
  intro k
  rw [column_bit,splice_bit,lo_cp,hi_cp,ite_eq_left rfl]

theorem splice_other (r w : Real M) {i j : N M} (h : j ≠ i) :
    column (splice r w i) j = column r j := by
  apply Real.by_bit
  intro k
  rw [column_bit,splice_bit,lo_cp,ite_eq_right h,column_bit]

theorem splice_rule (p : Op M) (R r w : Real M) (n : N M) :
    let s := splice r w (S n)
    Cyl (selected (focus p) R s) (S n) =
      extend (Cyl (selected (focus p) R r) n) (bit w (indexAt p R (column r 0) n)) := by
  have z := splice_other r w (Ne.symm (sn n))
  have h := prior_agree p R n z (fun j l => splice_other r w (ne_of_lt (ss.mpr l)))
  dsimp only
  rw [cyl_extend,cyl_eq h,focus_selected,z,splice_same]

end RR.Internal.Consumer
