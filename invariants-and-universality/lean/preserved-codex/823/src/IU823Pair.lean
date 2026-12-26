import IU823IterFO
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

theorem Num.add (u : Num A i) (v : Num A j) : Num A (fun a => plus (i a) (j a)) :=
  Num.iter (s:=fun _ _ c => S c) u v (by fo)
theorem Num.pred (u : Num A i) : Num A (fun a => IU823FO.pred (i a)) :=
  Num.iter (s:=fun _ x _ => x) (Num.const _) u (by fo)
theorem Num.tri (u : Num A i) : Num A (fun a => IU823FO.tri (i a)) :=
  Num.iter (s:=fun _ x c => plus c (S x)) (Num.const _) u (by apply Num.add <;> fo)
theorem Num.cp (u : Num A i) (v : Num A j) : Num A (fun a => IU823FO.cp (i a) (j a)) :=
  (u.add v).tri.add v
theorem Num.lo (u : Num A i) : Num A (fun a => IU823FO.lo (i a)) :=
  Num.pick (r:=fun a x => ∃ b, IU823FO.cp x b = i a) (by
    apply D.exN; apply Num.eq; · apply Num.cp <;> fo
    fo)
theorem Num.hi (u : Num A i) : Num A (fun a => IU823FO.hi (i a)) :=
  Num.pick (r:=fun a x => ∃ b, IU823FO.cp b x = i a) (by
    apply D.exN; apply Num.eq; · apply Num.cp <;> fo
    fo)

syntax "fo2" : tactic
macro_rules
  | `(tactic| fo2) => `(tactic| first
    | with_reducible apply Num.add | with_reducible apply Num.tri
    | with_reducible apply Num.pred | with_reducible apply Num.lo
    | with_reducible apply Num.hi | with_reducible apply Num.cp
    | with_reducible apply Num.cond | fo1)
macro "fd" : tactic => `(tactic| repeat' fo2)

theorem stS : Step (M:=M) (fun _ j => S j) := fun _ h => h.s
theorem stT : Step (M:=M) (fun i j => plus j (S i)) := fun h k => k.add h.s
@[simp] theorem p0 (a : N M) : plus a 0 = a := iter_zero _ stS
@[simp] theorem ps (a b : N M) : plus a (S b) = S (plus a b) := iter_succ _ stS _
@[simp] theorem t0 : tri (0 : N M) = 0 := iter_zero _ stT
theorem ts (a : N M) : tri (S a) = plus (tri a) (S a) := iter_succ _ stT _
@[simp] theorem pred_s (a : N M) : pred (S a) = a :=
  iter_succ (s:=fun i _ => i) _ (fun h _ => h) a

@[simp] theorem zp (a : N M) : plus 0 a = a := by
  apply D.ind (r:=fun i => plus 0 i = i) _ (p0 _) _ a
  · fd
  · intro i h; rw [ps,h]
theorem sp (a b : N M) : plus (S a) b = S (plus a b) := by
  apply D.ind (r:=fun i => plus (S a) i = S (plus a i)) _ _ _ b
  · fd
  · simp
  · intro i h; rw [ps,h,ps]

theorem comm (a b : N M) : plus a b = plus b a := by
  apply D.ind (r:=fun i => plus a i = plus i a) _ _ _ b
  · fd
  · simp
  · intro i h; rw [ps,h,sp]

theorem monoL (a : N M) {b c : N M} (h : b ≤ c) : plus b a ≤ plus c a := by
  apply D.ind (r:=fun i => plus b i ≤ plus c i) _ _ _ a
  · fd
  · simpa
  · intro i u; rw [ps,ps]; exact monoS u
theorem monoR (a : N M) {b c : N M} (h : b ≤ c) : plus a b ≤ plus a c := by
  rw [comm a b,comm a c]; exact monoL a h
theorem strictR (a : N M) {b c : N M} (h : b < c) : plus a b < plus a c := by
  apply Sle.mp
  rw [← ps]
  exact monoR a (Sle.mpr h)
theorem leP (a b : N M) : a ≤ plus a b := by
  simpa using monoR a (zle b)
theorem leQ (a b : N M) : b ≤ plus a b := by
  rw [comm]; exact leP _ _
theorem leT (a : N M) : a ≤ tri a := by
  rcases casesN a with rfl|⟨i,rfl⟩
  · exact zle _
  · rw [ts]; exact leQ _ _
theorem monoT {a b : N M} (h : a ≤ b) : tri a ≤ tri b := by
  apply D.ind (r:=fun i => a ≤ i → tri a ≤ tri i) _ _ _ b h
  · fd
  · intro u; rw [anti u (zle _)]; exact refl _
  intro i ih e
  rcases e with e|e
  · rw [e]; exact refl _
  · rw [ts]; exact ll (ih (ltS.mp e)) (leP _ _)
theorem cpL (a b : N M) : a ≤ cp a b :=
  ll (leP _ _) (ll (leT _) (leP _ _))
theorem cpR (a b : N M) : b ≤ cp a b := leQ _ _
theorem cp_lt {a b c d : N M} (h : plus a b < plus c d) : cp a b < cp c d := by
  apply tll _ (ll (monoT (Sle.mpr h)) (leP _ _))
  rw [ts]
  exact strictR _ (ltS.mpr (leQ _ _))

theorem cancel {a b c : N M} (h : plus a b = plus a c) : b = c := by
  apply anti
  · exact (total b c).resolve_right fun e => ne_of_lt (strictR a e) h.symm
  · exact (total c b).resolve_right fun e => ne_of_lt (strictR a e) h

theorem cp_inj {a b c d : N M} (e : cp a b = cp c d) : a = c ∧ b = d := by
  have h : plus a b = plus c d := anti
    ((total _ _).resolve_right fun h => ne_of_lt (cp_lt h) e.symm)
    ((total _ _).resolve_right fun h => ne_of_lt (cp_lt h) e)
  unfold cp at e
  rw [h] at e
  obtain rfl := cancel e
  rw [comm a,comm c] at h
  exact ⟨cancel h,rfl⟩
@[simp] theorem lo_cp (a b : N M) : lo (cp a b) = a := by
  unfold lo; apply pick_spec
  · exact ⟨_,rfl⟩
  · rintro _ ⟨y,h⟩; exact (cp_inj h).1
@[simp] theorem hi_cp (a b : N M) : hi (cp a b) = b := by
  unfold hi; apply pick_spec
  · exact ⟨_,rfl⟩
  · rintro _ ⟨y,h⟩; exact (cp_inj h).2

def ev (a : N M) := plus a a
@[simp] theorem ev0 : ev (0 : N M) = 0 := p0 _
@[simp] theorem evS (a : N M) : ev (S a) = S (S (ev a)) := by unfold ev; rw [ps,sp]
theorem evlt {a b : N M} (h : a < b) : S (ev a) < ev b := by
  apply Sle.mp
  rw [← evS]
  exact ll (monoL _ (Sle.mpr h)) (monoR _ (Sle.mpr h))
theorem parity (a : N M) : ∃ i, a = ev i ∨ a = S (ev i) := by
  apply D.ind (r:=fun a => ∃ i, a = ev i ∨ a = S (ev i)) _ ⟨0,.inl ev0.symm⟩ _ a
  · unfold ev; fd
  · rintro i ⟨j,rfl|rfl⟩
    · exact ⟨_,.inr rfl⟩
    · exact ⟨_,.inl (evS _).symm⟩
end IU823FO
