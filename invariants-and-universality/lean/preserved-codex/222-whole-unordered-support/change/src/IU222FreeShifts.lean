import IU222ColumnPorts
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {a b i : N M}

theorem decide_eq_comp {o f g y z : Fn M} (u : Computes o f) (v : Computes o g)
    (h : Computes o y) (l : Computes o z) :
    Computes o (fun i => if f i = g i then y i else z i) := by
  apply (u.iflt v l (v.iflt u l h)).cong
  intro i
  rcases split_lt (f i) (g i) with t|t
  · rw [ite_eq_left t,ite_eq_right (fun e => nlt (.inl e.symm) t)]
  rw [ite_eq_right (nlt t)]
  rcases t with e|e
  · rw [e,ite_eq_right (ir _),ite_eq_left rfl]
  rw [ite_eq_left e,ite_eq_right (fun z => nlt (.inl z) e)]

theorem column_comp (o : Fn M) (a b : N M) : Computes o (columnMove a b) := by
  let l := Computes.ident.left (o:=o)
  let r := Computes.ident.right (o:=o)
  have z : Computes o (widen a) :=
    (l.iflt (Computes.kon _) l l.succ).pair r
  have t : Computes o (narrow b) :=
    (l.iflt (Computes.kon _) l l.prev).pair r
  exact decide_eq_comp l (Computes.kon (port b)) (z.ap r) ((Computes.kon _).pair t)

def partner (a : N M) := if hi (div2 a) = 0 then S a else pred a

theorem partner_even (i : N M) : partner (ev i) = S (ev i) := by
  rw [partner,div_even,hi_cp,ite_eq_left rfl]

theorem partner_odd (i : N M) : partner (S (ev i)) = ev i := by
  rw [partner,div_odd,hi_cp,ite_eq_right nz,pred_s]

theorem partner_partner (a : N M) : partner (partner a) = a := by
  rcases parity a with ⟨i,rfl|rfl⟩
  · rw [partner_even,partner_odd]
  rw [partner_odd,partner_even]

theorem partnerD {a : Γ → N M} (l : Num A a) : Num A (fun t => partner (a t)) :=
  (FnV.fixed (show Computes (fun _ : N M => 0) partner from
    (compDiv _).right.ifz Computes.ident.succ Computes.ident.prev).1).call l

def gen (a : N M) := columnMove a (partner a)

theorem gen_back (a i : N M) : gen (partner a) (gen a i) = i := by
  simp only [gen,partner_partner,column_round]

theorem gen_comp (x : Real M) (a : N M) : Computes (bit x) (gen a) :=
  column_comp _ _ _

theorem genD {a i : Γ → N M} (h : Num A a) (k : Num A i) :
    Num A (fun z => gen (a z) (i z)) := by
  let t := (partnerD h).s.s
  let s := h.s.s
  exact Num.cond (k.lo.eq t)
    ((Num.cond (k.hi.lo.lt s) k.hi.lo k.hi.lo.s).cp k.hi.hi)
    (s.cp ((Num.cond (k.lo.lt t) k.lo k.lo.pred).cp k.hi))

def shifts (a : N M) := Reindex (columnStep (gen a))

theorem shiftsD : Signals M (@shifts M) := by
  intro Γ A i r h y
  apply reindexD _ y
  let k := Num.norm (V.last A)
  exact ((FnV.fixed (rowUp_comp (fun _ => 0)).1).call k.lo).cp (genD h.up k.hi)

theorem shift_family (x : Real M) (m : N M) : Symmetries x m shifts := by
  intro a _
  have v (i : N M) : gen a (gen (partner a) i) = i := by
    simpa only [partner_partner] using gen_back (partner a) i
  refine ⟨_,_,_,step_comp (gen_comp x a),back_comp (gen_comp x (partner a)),
    back_step (gen_back a),step_back v,tag_le 0 _,fun r => ?_⟩
  apply Real.by_bit; intro i
  exact (zero_bit (by rw [tag_bit,ite_eq_right (lt0 _)])).symm

theorem shift_rises (m : N M) : RisingRows m shifts := by
  intro a _ j u
  refine ⟨gen a u,fun r => ?_⟩
  rw [shifts,reindex_bit (step_comp (gen_comp r a)).1,columnStep,lo_cp,hi_cp,rise_even]

end IU222FO.Decode
