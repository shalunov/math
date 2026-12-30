import RR.ModelCone
import RR.ModelDegreeGraph
import YuDCChoices

/-! The game for a definable cofinal collection of reals, in the model's
own naturals. The selected map is induced by one internal strategy. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

def Cofinal (P : Real M → Prop) := ∀ b, ∃ r, TLe b r ∧ P r

def outcome (s : Fn M) (v : Real M) := tape (runII s (bit v))

theorem outcomeD {s : Fn M} (h : Inside s) (a : RV A x) :
    RV A (fun t => outcome s (x t)) := (runIID h a.bit).tape

theorem field_of_def {f : Real M → Real M}
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M}, RV A x → RV A (fun t => f (x t))) :
    Field (fun x => (f x).v) := by
  obtain ⟨G,w⟩ := replace (M.power M.omega) ((V.root M).ord (d (RV.view (V.root M))).v)
  refine ⟨G,fun z => (w _).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,m,rfl⟩
    let r : Real M := ⟨a,(M.power_spec _ _).mp m⟩
    exact ⟨r,by change M.ordered r.v (f (view M r.v)).v = _; rw [view_eq]⟩
  rintro ⟨v,rfl⟩
  exact ⟨v.v,(M.power_spec _ _).mpr v.sub,by rw [view_eq]⟩

theorem outcome_agree {s : Fn M} (h : Inside s) {v w : Real M} {n : N M}
    (e : Agree v w n) : Agree (outcome s v) (outcome s w) n := by
  intro l hl
  have q : Prefix (bit v) (bit w) (S l) := fun _ hi => e _ (tll hi (Sle.mpr hl))
  rw [outcome,outcome,(runII_in h (bitIn v)).bit_tape,(runII_in h (bitIn w)).bit_tape,
    II_causal h (bitIn v) (bitIn w) q]

structure Selected (P : Real M → Prop) (f : Real M → Real M) : Prop where
  strategy : ∃ s, Inside s ∧ f = outcome s
  field : Field (fun v => (f v).v)
  continuous : ∀ {v w n}, Agree v w n → Agree (f v) (f w) n
  member : ∀ v, P (f v)
  above : ∀ v, TLe v (f v)
  same : OnCone (fun v => degree v = degree (f v))

theorem select (ad : AD M) {P : Real M → Prop} (d : Region M P) (c : Cofinal P) :
    ∃ f, Selected P f := by
  let I (p q : Fn M) := ¬ (P (tape q) ∧ TLe (tape p) (tape q))
  have a : PayDef M I := fun v w =>
    ((d (FnV.rd w).tape).and (D.TLe (FnV.rd v).tape (FnV.rd w).tape)).neg
  rcases determine ad a with ⟨s,h,win⟩ | ⟨s,h,win⟩
  · obtain ⟨r,u,p⟩ := c (code s)
    have b := bitIn r
    have t := win _ _ (runI_in h b) b (playsI h b)
    unfold I at t
    rw [tape_id] at t
    exact (t ⟨p,tape_le (computeRunI (codeRead h u) (Computes.self b))⟩).elim
  have m (v : Real M) : P (outcome s v) ∧ TLe v (outcome s v) := by
    have b := bitIn v
    have t := not_not.mp (win _ _ b (runII_in h b) (playsII h b))
    rwa [tape_id] at t
  refine ⟨outcome s,⟨s,h,rfl⟩,field_of_def (fun x => outcomeD h x),
    fun e => outcome_agree h e,fun v => (m v).1,fun v => (m v).2,code s,?_⟩
  intro v hv
  exact (degree_eq _ _).mpr ⟨(m v).2,tape_le (computeRunII (codeRead h hv)
    (Computes.self (bitIn v)))⟩

theorem cone_dichotomy (ad : AD M) {P : Real M → Prop} (d : Region M P)
    (inv : ∀ r s, degree r = degree s → P r → P s) :
    OnCone P ∨ OnCone (fun v => ¬ P v) := by
  by_cases c : Cofinal P
  · exact .inl (cone_of_cofinal ad P d inv c)
  obtain ⟨b,h⟩ := Classical.not_forall.mp c
  exact .inr ⟨b,fun v l p => h ⟨v,l,p⟩⟩

def rowTape (H : M.obj) (n : N M) := view M (read M H n.v)
def diagonal (H : M.obj) := tape (fun i => bit (rowTape H (lo i)) (hi i))

theorem diagonal_le (H : M.obj) (n : N M) : TLe (rowTape H n) (diagonal H) := by
  have q : Inside (fun i => bit (rowTape H (lo i)) (hi i)) := by
    let a := Num.norm (V.root M)
    exact graph_exists ((RV.view ((V.const H).rd a.lo.v)).bit.call a.hi)
  apply ((Computes.self (bitIn (diagonal H))).ap ((Computes.kon n).pair Computes.ident)).cong
  intro i
  simp only [diagonal,q.bit_tape,lo_cp,hi_cp,bit_bool]

theorem cofinal_countable (dc : DC M) {P : N M → Real M → Prop} (d : ChoiceDef M P)
    (h : Cofinal (fun x => ∃ i, P i x)) : ∃ i, Cofinal (P i) := by
  let Q (i : N M) (b : Real M) := ¬ ∃ x, TLe b x ∧ P i x
  have v : ChoiceDef M Q := by
    intro Γ A i x a b
    apply D.neg
    apply D.exR
    let y := RV.view (V.last A)
    exact (D.TLe b.up y).and (d a.up y)
  apply Classical.byContradiction
  intro bad
  have all (n : N M) : ∃ b, Q n b :=
    Classical.not_forall.mp fun k => bad ⟨n,k⟩
  obtain ⟨_,H,G,_⟩ := finite_choice_chain dc v all
  obtain ⟨x,b,n,p⟩ := h (diagonal H)
  obtain ⟨r,e,k⟩ := G.2 n
  have a := diagonal_le H n
  rw [rowTape,e,view_eq] at a
  exact k ⟨x,a.trans b,p⟩

theorem select_countable (ad : AD M) (dc : DC M) {P : N M → Real M → Prop}
    (d : ChoiceDef M P) (h : Cofinal (fun x => ∃ i, P i x)) :
    ∃ i f, Selected (P i) f := by
  obtain ⟨i,c⟩ := cofinal_countable dc d h
  exact ⟨i,select ad (fun x => d (Num.const _) x) c⟩

end FirstJump.Internal.Shifted

namespace FirstJump.Internal.Shifted
open RR.Internal
universe u
variable {M : Model.{u}}

def InCollection (F : Real M → M.obj) (Q : N M → Real M → Real M → Prop)
    (i : N M) (x : Real M) := ∃ r, F x = degree r ∧ Q i x r

def DefCollection (M : Model.{u}) (Q : N M → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x y : Γ → Real M},
    Num A i → RV A x → RV A y → D A (fun t => Q (i t) (x t) (y t))

theorem select_degree (ad : AD M) (dc : DC M) {F : Real M → M.obj}
    (f : DegreeMap F) {Q : N M → Real M → Real M → Prop}
    (d : DefCollection M Q)
    (c : Cofinal (fun x => ∃ i, InCollection F Q i x)) :
    ∃ i v, Selected (InCollection F Q i) v := by
  refine select_countable ad dc ?_ c
  intro Γ A i x a b
  unfold InCollection
  apply D.exR
  let r := RV.view (V.last A)
  exact ((f.1.graph b.up).eq (V.degree r)).and (d a.up b.up r)

theorem select_graph (ad : AD M) (dc : DC M) {H : M.obj}
    (h : MapsDegrees M H) {Q : N M → Real M → Real M → Prop}
    (d : DefCollection M Q)
    (c : Cofinal (fun x => ∃ i, InCollection (pull M H) Q i x)) :
    ∃ i v, Selected (InCollection (pull M H) Q i) v :=
  select_degree ad dc (pull_degree h) d c

end FirstJump.Internal.Shifted
