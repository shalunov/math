import IU633Omega
import IU633OneRow
open IU16410 IU823FO Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def code (x : Real M) := graphOf (bit x)
theorem codeDef (d : RV A x) : V A (fun a => code (x a)) := d.bit.graph

theorem eval (r : Real M) (i : N M) (b : M.obj) :
    M.mem (M.ordered i.v b) (code r) ↔ b = (bit r i).v := by
  rw [code, (bitIn r).graph _]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨he,hb⟩ := op_inj (M:=M) h
    rwa [N.ext he]
  · rintro rfl; exact ⟨i,rfl⟩

theorem code_inj {r s : Real M} (h : code r = code s) : r = s := by
  apply Real.by_bit
  intro i
  apply N.ext
  rw [← eval, ← h, eval]

def two (M : Model.{u}) := M.pair M.empty (1 : N M).v
theorem bitMem (x : Real M) (i : N M) : M.mem (bit x i).v (two M) := by
  apply (M.pair_spec _ _ _).mpr
  unfold bit
  split
  · exact .inr rfl
  · exact .inl rfl

theorem code_fn (r : Real M) : (model M).fn (code r) M.omega (two M) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,rfl⟩ := ((bitIn r).graph _).mp ht
    exact (cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,i.ok,bitMem r i⟩
  · intro t y z hy hz
    obtain ⟨i,e⟩ := ((bitIn r).graph _).mp hy
    obtain ⟨j,f⟩ := ((bitIn r).graph _).mp hz
    have u := op_inj (M:=M) e
    have v := op_inj (M:=M) f
    obtain rfl := N.ext (u.1.symm.trans v.1)
    exact u.2.trans v.2.symm
  · intro t ht
    let i : N M := ⟨t,ht⟩
    exact ⟨_,bitMem r i,(eval r i _).mpr rfl⟩

theorem fn_code {f : M.obj} (h : (model M).fn f M.omega (two M)) :
    ∃ r : Real M, f = code r := by
  obtain ⟨s,hs⟩ := sep (M:=M) M.omega
    (p:=fun i => M.mem (M.ordered i (1 : N M).v) f) (by fo)
  let r : Real M := ⟨s,fun x hx => ((hs x).mp hx).1⟩
  have e (i : N M) : M.mem (M.ordered i.v (bit r i).v) f := by
    unfold bit
    split
    next q => exact ((hs _).mp q).2
    next q =>
      obtain ⟨y,hy,hp⟩ := h.2.2 _ i.ok
      rcases (M.pair_spec _ _ _).mp hy with rfl|rfl
      · exact hp
      · exact (q ((hs _).mpr ⟨i.ok,hp⟩)).elim
  refine ⟨r,M.ext _ _ fun z => ?_⟩
  rw [code, (bitIn r).graph _]
  constructor
  · intro hz
    obtain ⟨a,b,rfl,ha,_⟩ := (cart_spec (M:=M) _ _ _).mp (h.1 _ hz)
    let i : N M := ⟨a,ha⟩
    exact ⟨i,congrArg (M.ordered a) (h.2.1 hz (e i))⟩
  · rintro ⟨i,rfl⟩; exact e i

theorem tail_iff (r s : Real M) :
    (∃ n, M.mem n M.omega ∧ ∀ i, M.mem i M.omega → ¬ M.mem i n →
      ∀ b, M.mem (M.ordered i b) (code r) ↔ M.mem (M.ordered i b) (code s)) ↔ E0 r s := by
  constructor
  · rintro ⟨n,hn,k⟩
    refine ⟨⟨n,hn⟩,fun i hi => N.ext ?_⟩
    exact (eval s i _).mp ((k _ i.ok (nlt hi) _).mp ((eval r i _).mpr rfl))
  · rintro ⟨n,h⟩
    refine ⟨n.v,n.ok,fun i hi he b => ?_⟩
    let j : N M := ⟨i,hi⟩
    exact (eval r j b).trans (by rw [h j ((total n j).resolve_right he)]; exact (eval s j b).symm)

theorem eDef (d : RV A x) (e : RV A y) : D A (fun a => E0 (x a) (y a)) := by
  unfold E0
  apply D.exN; apply D.allN; apply D.imp
  · fo
  exact Num.eq (d.up.up.bit.call (Num.norm (V.last _))) (e.up.up.bit.call (Num.norm (V.last _)))

theorem eRefl (r : Real M) : E0 r r := ⟨0,fun _ _ => rfl⟩
theorem eSymm {r s : Real M} : E0 r s → E0 s r
  | ⟨n,h⟩ => ⟨n,fun i hi => (h i hi).symm⟩
theorem eTrans {r s t : Real M} : E0 r s → E0 s t → E0 r t
  | ⟨n,h⟩,⟨k,g⟩ => ⟨cp n k, fun i hi =>
    (h i (ll (cpL _ _) hi)).trans (g i (ll (cpR _ _) hi))⟩

theorem rangeR {f : Real M → M.obj} (d : V (base M) (fun x => f (view M x))) :
    ∃ b, ∀ t, M.mem t b ↔ ∃ r, t = f r := by
  obtain ⟨b,h⟩ := replace (M:=M) (M.power M.omega) d
  refine ⟨b,fun t => (h t).trans ⟨?_,?_⟩⟩
  · rintro ⟨s,_,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨r,rfl⟩; exact ⟨r.v,(M.power_spec _ _).mpr r.sub,by rw [view_eq]⟩

end IU633FO
