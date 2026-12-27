import IUS73Omitted
/-! On one positive closed piece, simultaneously record a representative
and all the one-bit obstructions to programs naming members of its class. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

open IU873.Machine (padded paddedD padded_complete)

def names (y : Real M) (p : N M) (z : Real M) :=
  degree z = degree y ∧ ∀ i, padded y p i = bit z i

theorem namesD (u : RV A y) (v : Num A i) (t : RV A z) :
    D A fun a => names (y a) (i a) (z a) := by
  apply D.and ((V.degree t).eq (V.degree u))
  apply D.allN
  let n := Num.norm (V.last A)
  exact (paddedD u.up v.up n).eq (bitD t.up n)

def token (y : Real M) (t : N M) :=
  (lo t = 0 ∧ bit y (lo (hi t)) = hi (hi t)) ∨
  (lo t ≠ 0 ∧ ¬∃ z, names y (pred (lo t)) z ∧ bit z (lo (hi t)) = hi (hi t))

theorem tokenD (u : RV A y) (t : Num A i) : D A fun a => token (y a) (i a) := by
  let e := t.lo.eq (Num.const 0)
  apply D.or (e.and ((bitD u t.hi.lo).eq t.hi.hi))
  apply D.and e.neg
  apply D.neg
  apply D.exR
  let z := RV.view (V.last A)
  exact (namesD u.up t.lo.pred.up z).and ((bitD z t.hi.lo.up).eq t.hi.hi.up)

def CodeFor (I a H : M.obj) (x c : Real M) :=
  ∃ y : Real M, degree y = output I a H x ∧ ∀ i, bit c i = 1 ↔ token y i

theorem codeD (I a H : M.obj) (v : RV A x) (t : RV A z) :
    D A fun r => CodeFor I a H (x r) (z r) := by
  apply D.exR
  let y := RV.view (V.last A)
  apply D.and ((V.degree y).eq (outD _ _ _ v.up))
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact ((bitD t.up.up i).eq (Num.const 1)).iff (tokenD y.up i)

def Labels (I a H : M.obj) (W C : Real M) :=
  ∀ x, ¬OpenAt W 0 x → ∃ y : Real M, degree y = output I a H x ∧
    ∀ i, OpenAt C i x ↔ token y i

theorem labels (ad : AD M) (h : ImageLaw I a H b) :
    ∃ W C k, Large W k ∧ Labels I a H W C := by
  let Q := fun z => ∃ x c : Real M, z = M.ordered x.v c.v ∧ CodeFor I a H x c
  have d : D (base M) Q := by
    apply D.exR; apply D.exR
    let x := (RV.view (V.last (base M))).up
    let c := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (x.v.ord c.v)).and (codeD _ _ _ x c)
  obtain ⟨R,r⟩ := sep (M.power (M.power (M.power M.omega))) d
  have v : Total M R := by
    intro x
    obtain ⟨y,e⟩ := (mem_degrees _).mp (output_mem (a:=a) h.1 x)
    let f := fun i => if token y i then (1:N M) else 0
    have u : Inside f := graph_exists (Num.cond
      (tokenD (RV.const _) (Num.norm (V.root M))) (Num.const 1) (Num.const 0))
    let c := tape f
    refine ⟨c,(r _).mpr ⟨pair_bound ((M.power_spec _ _).mpr x.sub)
      ((M.power_spec _ _).mpr c.sub),x,c,rfl,y,e.symm,fun i => ?_⟩⟩
    unfold c
    rw [u.bit_tape]
    by_cases q : token y i <;> simp [f,q,Ne.symm nz]
  have t : Positive (M:=M) (fun _ => True) :=
    fun w => fair_false M (fair_mono w (fun _ q => q trivial))
  obtain ⟨B,k,l,_⟩ := positive_closed ad (P:=fun x => x.v = x.v) (fun x => x.eq x) (fun r => t (fair_mono r (fun _ j _ => j rfl)))
  obtain ⟨W,g,⟨C,f⟩,_⟩ := positive_piece ad v l
  refine ⟨W,C,_,g,fun x hx => ?_⟩
  obtain ⟨c,p,u⟩ := f x hx
  obtain ⟨z,s,e,w⟩ := ((r _).mp p).2
  obtain ⟨e₁,e₂⟩ := op_inj (M:=M) e
  rw [← Real.ext e₁,← Real.ext e₂] at w
  obtain ⟨y,a₁,a₂⟩ := w
  exact ⟨y,a₁,fun i => (u i).symm.trans (a₂ i)⟩

def clash (C : Real M) (p : N M) (x z : Real M) :=
  ∃ i v, OpenAt C (cp 0 (cp i v)) x ∧ OpenAt C (cp (S p) (cp i v)) z

theorem collision {W C : Real M} (h : Labels I a H W C) {x z : Real M}
    (v : ¬OpenAt W 0 x) (u : ¬OpenAt W 0 z) :
    output I a H x = output I a H z ↔ ∃ p, ¬clash C p x z := by
  obtain ⟨y,e,t⟩ := h _ v
  obtain ⟨w,f,s⟩ := h _ u
  have root (i j) : OpenAt C (cp 0 (cp i j)) x ↔ bit y i = j := by
    rw [t];simp [token]
  have block (i j p) : OpenAt C (cp (S p) (cp i j)) z ↔
      ¬∃ r, names w p r ∧ bit r i = j := by
    rw [s];simp [token,sn]
  constructor
  · intro q
    have g := e.trans (q.trans f.symm)
    obtain ⟨p,a⟩ := padded_complete (((degree_eq _ _).mp g).1)
    refine ⟨p,?_⟩
    rintro ⟨i,j,l,m⟩
    exact (block i j p).mp m ⟨y,⟨g,a⟩,(root i j).mp l⟩
  rintro ⟨p,l⟩
  have ok (i) : ∃ r, names w p r ∧ bit r i = bit y i := by
    apply byContradiction
    intro a
    exact l ⟨i,_,(root i _).mpr rfl,(block _ _ _).mpr a⟩
  obtain ⟨r,⟨g,a⟩,_⟩ := ok 0
  have eq : r = y := Real.by_bit fun i => by
    obtain ⟨_,⟨_,b⟩,c⟩ := ok i
    exact (a i).symm.trans ((b i).trans c)
  rw [← e,← f,← eq,g]
end IU873Support
