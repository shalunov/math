import YuMassCode

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

variable {r s : Γ → Real M} {f g : Real M → Real M}

theorem real_graph (d : ∀ {Γ : Type u} {A : Ctx M Γ} {r : Γ → Real M}, RV A r →
    RV A (fun z => f (r z))) : Field (fun a => (f a).v) := by
  obtain ⟨G,w⟩ := replace (M.power M.omega) ((V.root M).ord (d (RV.view (V.root M))).v)
  refine ⟨G,fun z => (w _).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,m,rfl⟩
    let b : Real M := ⟨a,(M.power_spec _ _).mp m⟩
    exact ⟨b,by change M.ordered b.v (f (view M b.v)).v = _; rw [view_eq]⟩
  rintro ⟨x,rfl⟩
  exact ⟨x.v,(M.power_spec _ _).mpr x.sub,by rw [view_eq]⟩

theorem RealMap.apply (h : RealMap f) (d : RV A r) :
    RV A (fun z => f (r z)) := h.1.graph d

def RuleIn (p : Real M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {r : Γ → Real M} {i : Γ → N M},
    RV A r → Num A i → D A (fun z => p (r z) (i z))

def form (p : Real M → N M → Prop) (x : Real M) :=
  tape (fun i => if p x i then 1 else 0)

theorem formD {p : Real M → N M → Prop} (d : RuleIn p) (v : RV A r) :
    RV A (fun z => form p (r z)) := by
  apply FnV.tape
  exact Num.cond (d v.up (Num.norm (V.last _))) (Num.const _) (Num.const _)

theorem form_bit {p : Real M → N M → Prop} (d : RuleIn p) (x : Real M) (i : N M) :
    bit (form p x) i = 1 ↔ p x i := by
  have h : Inside (fun n => if p x n then (1:N M) else 0) :=
    graph_exists (Num.cond (d (RV.const x) (Num.norm (V.root M))) (Num.const _) (Num.const _))
  rw [form,h.bit_tape]
  by_cases a : p x i <;> simp [a,Ne.symm nz]

theorem form_map {p : Real M → N M → Prop} (d : RuleIn p)
    (b : ∀ i, Coded (cant M) (fun r => p r i)) : RealMap (form p) :=
  ⟨real_graph (fun v => formD d v),fun i => coded_congr _ (b i) (fun _ => form_bit d _ _)⟩

theorem open_map {p : Real M → N M → Prop} (d : RuleIn p)
    (b : ∀ i, Coded (cant M) (fun r => p r i)) :
    ∃ f, RealMap f ∧ ∀ r w, Mark (f r) 0 w ↔ p r w := by
  have t : RuleIn (fun r w => p r (hi w)) := fun v i => d v i.hi
  exact ⟨_,form_map t (fun i => b _),fun r w => bit_one.symm.trans
    ((form_bit t r (cp 0 w)).trans (by simp only [hi_cp]))⟩

theorem whole {P : Real M → Prop} (b : Visible (cant M) (fun z => P (view M z))) :
    Coded (cant M) P :=
  coded_congr _ b (fun r => by change P r ↔ P (view M r.v); rw [view_eq])

def rowReal (z : Real M) (i : N M) := tape (fun n => bit z (cp i n))
theorem rowRealD (v : RV A r) (n : Num A i) :
    RV A (fun z => rowReal (r z) (i z)) :=
  FnV.tape (t:=fun z j => bit (r z) (cp (i z) j))
    (bitD v.up (n.up.cp (Num.norm (V.last _))))

theorem rowReal_bit (z : Real M) (i n : N M) : bit (rowReal z i) n = bit z (cp i n) := by
  have t := (Computes.self (bitIn z)).ap ((Computes.kon i).pair Computes.ident)
  exact (t.1.bit_tape n).trans (bit_bool z _)

theorem pack_real {F : N M → Real M} (d : ListIn F) :
    ∃ z : Real M, ∀ i, rowReal z i = F i := by
  let u := Num.norm (V.root M)
  have h : Inside (fun n => bit (F (lo n)) (hi n)) := graph_exists (bitD (d u.lo) u.hi)
  refine ⟨tape (fun n => bit (F (lo n)) (hi n)),fun i => Real.by_bit fun n => ?_⟩
  exact (rowReal_bit (tape (fun n => bit (F (lo n)) (hi n))) i n).trans
    (by rw [h.bit_tape,lo_cp,hi_cp,bit_bool])

def inspect (z x : Real M) (i : N M) :=
  Well (rowReal z i) ∧ eval (cant M) (rowReal z i) x.v
def unpack (z : Real M) := form (inspect z)

theorem inspectD (v : RV A r) (u : RV A s) (n : Num A i) :
    D A (fun a => inspect (r a) (s a) (i a)) :=
  (wellD (rowRealD v n)).and (IU8111DC.evalD _ (rowRealD v n) u.v)

theorem unpackD (v : RV A r) (u : RV A s) :
    RV A (fun a => unpack (r a) (s a)) := by
  apply FnV.tape
  exact Num.cond (inspectD v.up u.up (Num.norm (V.last _))) (Num.const _) (Num.const _)

theorem unpack_map (dc : DC M) (z : Real M) : RealMap (unpack z) := by
  apply form_map (p:=inspect z) (fun u i => inspectD (RV.const z) u i)
  intro i
  by_cases d : Well (rowReal z i)
  · exact ⟨_,d,fun _ => and_iff_right d⟩
  exact coded_congr _ (fixed dc (cant M) False) fun _ => iff_false_intro (fun h => d h.1)

theorem represents_map (dc : DC M) (h : RealMap f) : ∃ z : Real M, unpack z = f := by
  obtain ⟨G,_,_,w⟩ := h.codebook dc
  obtain ⟨z,e⟩ := pack_real (F:=entry M G) (fun n => entryD (V.const G) n)
  refine ⟨z,funext fun r => Real.by_bit fun i => (bit_eq _ _ _).mpr ?_⟩
  have t : RuleIn (inspect z) := fun v n => inspectD (RV.const z) v n
  rw [unpack,form_bit t,inspect,e,and_iff_right (w i).1]
  exact ((w i).2.2 r).symm

end IU8114.Transport
