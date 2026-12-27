import IU823Ops
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {o a b : Fn M}

theorem Real.ext {r s : Real M} (h : r.v = s.v) : r = s := by cases r; cases s; congr
theorem Real.by_mem {r s : Real M}
    (e : ∀ i : N M, M.mem i.v r.v ↔ M.mem i.v s.v) : r = s := by
  apply Real.ext
  exact M.ext _ _ fun a => ⟨fun h => (e ⟨_,r.sub a h⟩).mp h,fun h => (e ⟨_,s.sub a h⟩).mpr h⟩
theorem Real.by_bit {r s : Real M} (e : ∀ i, bit r i = bit s i) : r = s := by
  apply Real.by_mem
  intro i
  have h := e i
  unfold bit at h
  by_cases a : M.mem i.v r.v <;> by_cases b : M.mem i.v s.v <;>
    simp [a,b,nz,Ne.symm nz] at h ⊢
@[simp] theorem bit_bool (r : Real M) (i : N M) : bool (bit r i) = bit r i := by
  unfold bit; split <;> simp

def Represents (f : Fn M) (s : M.obj) :=
  M.sub s M.omega ∧ ∀ n : N M, M.mem n.v s ↔ f n ≠ 0
def raw (f : Fn M) := pick M.empty (Represents f)
def tape (f : Fn M) : Real M := by
  refine ⟨raw f,?_⟩
  rcases (pick_iff M.empty (Represents f) (raw f)).mp rfl with ⟨h,_⟩|⟨h,_⟩
  · exact h.1
  · rw [h]; exact fun _ e => (M.empty_spec _ e).elim

theorem repr_unique {s u : M.obj} (h : Represents a s) (d : Represents a u) : s = u :=
  congrArg Real.v (Real.by_mem (r:=⟨_,h.1⟩) (s:=⟨_,d.1⟩) fun i => (h.2 i).trans (d.2 i).symm)
theorem Inside.spec (h : Inside a) : Represents a (tape a).v := by
  obtain ⟨f,rfl⟩ := h.repr
  obtain ⟨s,d⟩ := sep (M:=M) M.omega (p:=fun z => val M f (asN M z) ≠ 0) (by fg)
  have t : Represents (val M f) s := by
    refine ⟨fun z hz => ((d z).mp hz).1,fun n => ?_⟩
    rw [d,asN_v,and_iff_right n.ok]
  change Represents _ (raw _)
  rw [raw,pick_spec (p:=Represents (val M f)) t (fun _ e => repr_unique e t)]
  exact t

theorem Inside.bit_tape (h : Inside a) (i : N M) : bit (tape a) i = bool (a i) := by
  unfold bit bool
  by_cases e : a i = 0 <;> simp [h.spec.2,e]

def RV (A : Ctx M Γ) (x : Γ → Real M) := V A (fun a => (x a).v)
theorem RV.up (h : RV A x) : RV A.up (fun a => x a.1) := V.up h
theorem RV.v (h : RV A x) : V A (fun a => (x a).v) := h
theorem RV.const (r : Real M) : RV A (fun _ => r) := V.const _
theorem RV.bit (h : RV A x) : FnV A (fun a => IU823FO.bit (x a)) := by
  unfold FnV IU823FO.bit
  apply Num.cond
  · exact (Num.norm (V.last _)).v.mem h.up.v
  · exact Num.const _
  · exact Num.const _
theorem bitIn (x : Real M) : Inside (bit x) := ((RV.const (A:=base M) x).bit).internal M.empty

theorem FnV.tape {t : Γ → Fn M} (d : FnV A t) : RV A (fun a => IU823FO.tape (t a)) := by
  apply V.pick (r:=fun a s => Represents (t a) s) (V.const _)
  obtain ⟨u,h,rfl⟩ := d.repr
  unfold Represents Sets.sub
  fg

def view (M : Model.{u}) (z : M.obj) :=
  tape (M:=M) (fun i => if M.mem i.v z then 1 else 0)
theorem view_eq (r : Real M) : view M r.v = r :=
  Real.by_bit fun i => ((bitIn r).bit_tape i).trans (bit_bool _ _)
theorem RV.view (h : V A f) : RV A (fun a => IU823FO.view M (f a)) := by
  apply FnV.tape
  unfold FnV; fg

theorem D.exR {r : Γ → Real M → Prop}
    (d : D A.up (fun x => r x.1 (view M x.2))) : D A (fun x => ∃ n, r x n) :=
  (D.ex (r:=fun a x => r a (view M x)) d).congr fun a =>
    ⟨fun ⟨x,h⟩ => ⟨_,h⟩,fun ⟨n,h⟩ => ⟨n.v,by rwa [view_eq]⟩⟩

theorem D.TLe (u : RV A x) (v : RV A y) : D A (fun a => IU823FO.TLe (x a) (y a)) :=
  D.comp v.bit u.bit

syntax "fo5" : tactic
macro_rules
  | `(tactic| fo5) => `(tactic| first
    | with_reducible apply D.exR | with_reducible apply RV.view
    | with_reducible apply RV.const | with_reducible apply D.TLe
    | with_reducible apply RV.v | fo4)
macro "fr" : tactic => `(tactic| repeat' fo5)

theorem degree_spec (r : Real M) : Degree r (degree r) := by
  obtain ⟨s,h⟩ := sep (M:=M) (M.power M.omega)
    (p:=fun z => ∃ y : Real M, z = y.v ∧ TLe r y ∧ TLe y r) (by fr)
  have d : Degree r s := by
    intro z
    rw [h]
    exact ⟨And.right,by rintro u; refine ⟨?_,u⟩; obtain ⟨y,rfl,_⟩ := u;
                          exact (M.power_spec _ _).mpr y.sub⟩
  have e : ∀ v, Degree r v → v = s := fun v hv => M.ext _ _ fun x => (hv x).trans (d x).symm
  rwa [degree,pick_spec d e]

theorem V.degree (u : RV A x) : V A (fun a => IU823FO.degree (x a)) := by
  apply V.pick (r:=fun a z => Degree (x a) z) (V.const _)
  have d := u.up.up.up
  unfold Degree
  fr <;> exact d

theorem TLe.refl (r : Real M) : TLe r r := Computes.self (bitIn _)
theorem TLe.trans {r s t : Real M} (h : TLe r s) (k : TLe s t) : TLe r t :=
  Computes.trans k h

theorem degree_eq (r s : Real M) : degree r = degree s ↔ TLe r s ∧ TLe s r := by
  constructor
  · intro e
    have h := (degree_spec r r.v).mpr ⟨_,rfl,TLe.refl _,TLe.refl _⟩
    rw [e] at h
    obtain ⟨x,u,b,c⟩ := (degree_spec s _).mp h
    obtain rfl := Real.ext u
    exact ⟨c,b⟩
  · rintro ⟨a,b⟩
    apply M.ext; intro z; rw [degree_spec,degree_spec]
    exact ⟨fun ⟨x,e,p,q⟩ => ⟨x,e,b.trans p,q.trans a⟩,
      fun ⟨x,e,p,q⟩ => ⟨x,e,a.trans p,q.trans b⟩⟩
end IU823FO
