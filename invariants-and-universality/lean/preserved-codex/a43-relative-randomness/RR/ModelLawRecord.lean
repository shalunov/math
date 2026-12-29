import RR.ModelEnclosures
import RR.ModelMassField

/-! Coordinates of a fair law record. An odd coordinate is the
probability of an internal open event. Even coordinates reserve the
base. The record is one internal field on the full event table. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Chart
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x : Γ → Real M}
variable {b U : Real M} {f : Fn M}

def Band (U : Real M) (i n a : N M) :=
  (∃ d, Reaches U i n a d) ∧ ¬ ∃ d, Reaches U i n (S a) d

def edge (U : Real M) (i n : N M) := minim (Band U i n)

theorem bandD (u : RV A x) (a : Num A i) (v : Num A j) (w : Num A k) :
    D A (fun z => Band (x z) (i z) (j z) (k z)) := by
  apply D.and
  · apply D.exN
    exact reachesD u.up a.up v.up w.up (Num.norm (V.last A))
  apply D.neg
  apply D.exN
  exact reachesD u.up a.up v.up w.s.up (Num.norm (V.last A))

theorem edgeD (u : RV A x) (a : Num A i) (v : Num A j) :
    Num A (fun z => edge (x z) (i z) (j z)) :=
  minD (P:=fun z => Band (x z) (i z) (j z)) (bandD u.up a.up v.up (Num.norm (V.last _)))

theorem edge_spec (U : Real M) (i n : N M) : Band U i n (edge U i n) := by
  obtain ⟨d,a,h,g⟩ := near_stage U i n
  exact (min_spec (P:=Band U i n) (fun u => bandD (RV.const _) (Num.const _)
    (Num.const _) u) ⟨a,⟨d,h⟩,g⟩).1

theorem edge_order (U : Real M) (i n m : N M) :
    stretch (edge U i n) m ≤ stretch (S (edge U i m)) n := by
  obtain ⟨d,w⟩ := (edge_spec U i n).1
  have h : stretch (charge U i d) m ≤ stretch (S (edge U i m)) d :=
    (total _ _).resolve_right (fun e => (edge_spec U i m).2 ⟨d,.inr e⟩)
  apply cancel_stretch (n:=d)
  rw [stretch_swap,stretch_swap _ n]
  apply ll (stretch_mono _ w)
  rw [stretch_swap]
  exact stretch_mono _ h

def rows (b U : Real M) (z : N M) :=
  let t := div2 (lo z)
  let u := stretch (bit b (lo t)) (hi z)
  let v := edge U (lo t) (hi z)
  if hi t = 0 then cp u u else cp v (S v)

theorem rowsD (b : Real M) (u : RV A x) : FnV A (fun z => rows b (x z)) := by
  let t := Num.norm (V.last A)
  have h := (FnV.fixed (compDiv (Null M)).1).call t.lo
  have g := stretchD (bitD (RV.const b) h.lo) t.hi
  have e := edgeD u.up h.lo t.hi
  exact Num.cond (h.hi.eq (Num.const _)) (g.cp g) (e.cp e.s)

theorem rows_in (b U : Real M) : Inside (rows b U) :=
  (rowsD b (RV.const (A:=base M) U)).internal M.empty

theorem rows_brackets (b U : Real M) : Brackets (rows b U) := by
  refine ⟨rows_in b U,?_,?_⟩
  · intro i n
    rcases parity i with ⟨j,rfl|rfl⟩
    · simp only [rows,lo_cp,hi_cp,div_even,ite_true]
      exact .inr (next _)
    simp only [rows,lo_cp,hi_cp,div_odd,ite_eq_right nz]
    exact refl _
  intro i n m
  rcases parity i with ⟨j,rfl|rfl⟩
  · simp only [rows,lo_cp,hi_cp,div_even,ite_true]
    exact .inl (stretch_swap _ _ _)
  simp only [rows,lo_cp,hi_cp,div_odd,ite_eq_right nz]
  exact edge_order _ _ _ _

def law (b U : Real M) := record (rows b U)

theorem lawD (b : Real M) (u : RV A x) : RV A (fun z => law b (x z)) := by
  apply FnV.tape
  apply Num.cond
  · apply D.exN
    let a := (Num.norm (V.last A)).up
    let j := Num.norm (V.last A.up)
    have e := a.hi.hi.hi.hi.eq (Num.const 0)
    have w := (rowsD b u).up.up.call (a.lo.cp j)
    exact ((Num.cond e (Num.const _) (stretchD w.hi a.hi.hi.hi.lo)).add
      (stretchD a.hi.hi.lo j)).lt
        ((Num.cond e (stretchD w.lo a.hi.hi.hi.lo) (Num.const _)).add (stretchD a.hi.lo j))
  · exact Num.const _
  exact Num.const _

theorem law_field (b : Real M) : Field (fun U => (law b U).v) := by
  obtain ⟨G,w⟩ := replace (M.power M.omega)
    ((V.root M).ord (lawD b (RV.view (V.root M))).v)
  refine ⟨G,fun z => (w _).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,m,rfl⟩
    let r : Real M := ⟨a,(M.power_spec _ _).mp m⟩
    exact ⟨r,by change M.ordered r.v (law b (view M r.v)).v = _; rw [view_eq]⟩
  rintro ⟨X,rfl⟩
  exact ⟨X.v,(M.power_spec _ _).mpr X.sub,by rw [view_eq]⟩

def reserve (i t : N M) :=
  if t = 0 then cp (ev i) (cp 1 (cp 0 (cp 1 1)))
  else cp (ev i) (cp 0 (cp 1 (cp 1 0)))

theorem reserve_bit (b U : Real M) (i t : N M) (z : IU823FO.bool t = t) :
    bit (law b U) (reserve i t) = 1 ↔ bit b i = t := by
  rw [law,recorded (rows_in _ _)]
  have v : bit b i = 0 ∨ bit b i = 1 := by unfold bit; split <;> simp
  have lt (n : N M) : pow n < plus (pow n) (pow n) := by
    have h := strictR (pow n) (pow_pos n)
    rwa [p0] at h
  have a : t = 0 ∨ t = 1 := by
    rw [← z]; unfold IU823FO.bool; split <;> simp
  rcases a with rfl|rfl <;> rcases v with e|e <;>
    simp only [reserve,ite_true,ite_eq_right (sn 0),debt,credit,exponent,sign,rows,lo_cp,
      hi_cp,div_even,e,zero_stretch,show (1:N M) = S 0 from rfl,stretch_s,stretch_zero,zp,p0]
  · exact iff_of_true ⟨0,pow_pos 0⟩ trivial
  · exact iff_of_false (fun ⟨n,h⟩ => ir _ (trans h (lt n))) nz
  · exact iff_of_false (fun ⟨n,h⟩ => lt0 _ h) (Ne.symm nz)
  exact iff_of_true ⟨0,lt 0⟩ trivial

def readBase (M : Model.{u}) : Op M where
  live z := IU823FO.bool (hi (lo z)) = hi (lo z)
  need z := only (reserve (lo (lo z)) (hi (lo z)))
  test := Check.eq ident.left.right.bool ident.left.right
  asks := by
    have e := ident (o:=Null M) |>.left.left.add ident.left.left
    exact onlyPC (ident.left.right.ifz (e.pair (kon _)) (e.pair (kon _)))

theorem base_below (b U : Real M) : Below (Listing.graph b) (law b U) := by
  refine ⟨readBase M,?_⟩
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,listed,graph_spec]
  simp only [Hits,Fires,readBase,lo_cp,only_spec]
  exact ⟨fun ⟨_,a,h⟩ => (reserve_bit _ _ _ _ a).mp h,fun h => by
    have v := h ▸ bit_bool b (lo i) (M:=M)
    exact ⟨0,v,(reserve_bit _ _ _ _ v).mpr h⟩⟩

theorem law_names (b U : Real M) :
    ∃ L, Small L ∧ ∀ x, ¬AllOpen L x → Names (law b U) (reader M) x :=
  names (coordinates (rows_brackets b U))

end RR.Internal.Chart
