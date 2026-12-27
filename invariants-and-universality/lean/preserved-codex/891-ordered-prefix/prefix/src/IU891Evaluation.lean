import IU891Tuples

/-! Internally finite right-to-left evaluation, with an actual graph of
the accepted prefixes at every stage. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k : N M}
variable {p x y B C E : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable (w : Table M)

def Run (n : N M) (B : M.obj) (k : N M) (t : M.obj) :=
  read M t n.v = B ∧ ∀ i, k ≤ i → i < n →
    ∀ p, At w i p → (M.mem p (read M t i.v) ↔
      Big M (law w i) (fun x => M.mem (snoc i p x) (read M t (S i).v)))

theorem runD {a b : Γ → N M} {f g : Γ → M.obj}
    (u : Num A a) (v : V A f) (d : Num A b) (e : V A g) :
    D A (fun t => Run w (a t) (f t) (b t) (g t)) := by
  unfold Run law
  apply D.and
  · fo
  apply D.allN
  apply D.imp
  · fo
  apply D.imp
  · fo
  apply D.all
  apply D.imp (atD w (Num.norm (V.last A)).up (V.last _))
  apply D.iff
  · fo
  apply bigD
  · fo
  exact (snocV (Num.norm (V.last A)).up.up (V.last A.up).up (V.last _)).mem
    (e.up.up.up.rd (Num.norm (V.last A)).up.up.s.v)

def Holds (n : N M) (B : M.obj) (k : N M) (p : M.obj) :=
  ∃ t, Run w n B k t ∧ M.mem p (read M t k.v)

theorem holdsD {a b : Γ → N M} {f g : Γ → M.obj}
    (u : Num A a) (v : V A f) (d : Num A b) (e : V A g) :
    D A (fun t => Holds w (a t) (f t) (b t) (g t)) :=
  D.ex ((runD w u.up v.up d.up (V.last _)).and (e.up.mem ((V.last _).rd d.up.v)))

theorem build (n : N M) (B : M.obj) (le : k ≤ n) : ∃ t, Run w n B k t := by
  apply backwards (r:=fun i => ∃ t, Run w n B i t) _ _ _ le
  · intro Γ A a h
    exact D.ex (runD w (Num.const _) (V.const B) h.up (V.last _))
  · refine ⟨graphOn M M.omega (fun _ => B),rd_graph (V.const _) n.ok,?_⟩
    exact fun i a b => (nlt a b).elim
  intro i hi ih
  obtain ⟨t,tend,r⟩ := ih
  obtain ⟨L,hL⟩ := sep (tuples w i) (IU882.dBig (p:=fun q x => M.mem (snoc i q x) (read M t (S i).v)) (law w i)
    ((snocV (Num.const i) (V.root M).up (V.last _)).mem (V.const (read M t (S i).v))))
  let f := fun a => if a = i.v then L else read M t a
  have d : V (base M) f := V.ite ((V.root M).eq (V.const _)) (V.const _) ((V.const t).rd (V.root _))
  let z := graphOn M M.omega f
  have rd (j : N M) (l : i < j) : read M z j.v = read M t j.v := by
    rw [show read M z j.v = f j.v from rd_graph d j.ok]
    exact ite_eq_right (fun e => ne_of_lt l (N.ext e.symm))
  refine ⟨z,(rd _ hi).trans tend,fun j a b p hp => ?_⟩
  rw [rd (S j) (ltS.mpr a)]
  rcases a with rfl|lt
  · have e : read M z i.v = L := (rd_graph d i.ok).trans (ite_eq_left rfl)
    rw [e,hL,and_iff_right ((mem_tuples w _ _).mpr hp)]
  rw [rd j lt]
  exact r _ (Sle.mpr lt) b p hp

theorem shorten {t : M.obj} (run : Run w n B i t) (l : i ≤ j) : Run w n B j t :=
  ⟨run.1,fun a u => run.2 a (ll l u)⟩

theorem agree (valid : Valid w n) {s t : M.obj}
    (a : Run w n B k s) (b : Run w n B k t) (le : k ≤ n) (hp : At w k p) :
    M.mem p (read M s k.v) ↔ M.mem p (read M t k.v) := by
  suffices h : k ≤ k → ∀ q, At w k q →
      (M.mem q (read M s k.v) ↔ M.mem q (read M t k.v)) from h (refl _) p hp
  apply backwards (r:=fun l => k ≤ l → ∀ q, At w l q →
      (M.mem q (read M s l.v) ↔ M.mem q (read M t l.v))) _ _ _ le
  · intro Γ A i u
    apply D.imp
    · exact (Num.const k).le u
    apply D.all
    apply D.imp (atD w u.up (V.last _))
    fo <;> exact u.up
  · intro _ q _
    rw [a.1,b.1]
  intro i hi ih l q hq
  rw [a.2 _ l hi _ hq,b.2 _ l hi _ hq]
  exact big_congr (valid i hi).2 (fun _ hx =>
    ih (ll l (le_of_lt (next i))) _ (extend w hq (valid _ hi).1 hx))

theorem finish (n : N M) (B p : M.obj) : Holds w n B n p ↔ M.mem p B := by
  obtain ⟨t,h⟩ := build w n B (refl n)
  exact ⟨fun ⟨_,r,e⟩ => r.1 ▸ e,fun e => ⟨t,h,by rwa [h.1]⟩⟩

theorem step (valid : Valid w n) (hi : i < n) (hp : At w i p) :
    Holds w n B i p ↔ Big M (law w i) (fun x => Holds w n B (S i) (snoc i p x)) := by
  obtain ⟨t,r⟩ := build w n B (le_of_lt hi)
  have f := r.2 i (refl _) hi p hp
  have s := shorten w r (le_of_lt (next i))
  constructor
  · rintro ⟨u,run,h⟩
    exact (valid i hi).2.mono (f.mp ((agree w valid run r (le_of_lt hi) hp).mp h))
      (fun _ _ hx => ⟨t,s,hx⟩)
  · intro g
    refine ⟨t,r,f.mpr ((valid i hi).2.mono g ?_)⟩
    rintro x hx ⟨u,run,h⟩
    exact (agree w valid run s (Sle.mpr hi) (extend w hp (valid i hi).1 hx)).mp h

end IU891.Ordered
