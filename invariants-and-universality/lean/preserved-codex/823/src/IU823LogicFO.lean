import IU823Def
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

theorem pick_spec {X : Type u} {b y : X} {p : X → Prop} (h : p y)
    (u : ∀ z, p z → z = y) : pick b p = y := by
  unfold pick
  split
  next e => exact u _ e.choose_spec.1
  next e => exact False.elim (e ⟨_,h,u⟩)

theorem pick_iff {X : Type u} (b : X) (p : X → Prop) (y : X) :
    y = pick b p ↔ (p y ∧ ∀ z, p z → z = y) ∨
      (y = b ∧ ¬ ∃ x, p x ∧ ∀ z, p z → z = x) := by
  unfold pick
  split
  next e =>
    exact ⟨by rintro rfl; exact .inl e.choose_spec,
      fun h => h.elim (fun u => e.choose_spec.2 y u.1) (fun h => (h.2 e).elim)⟩
  next e => exact ⟨fun h => .inr ⟨h,e⟩,
    fun h => h.elim (fun u => (e ⟨y,u⟩).elim) And.left⟩

theorem V.pick {r : Γ → M.obj → Prop} (hb : V A f)
    (d : D A.up (fun x => r x.1 x.2)) : V A (fun a => IU823FO.pick (f a) (r a)) := by
  have k : D A.up.up (fun x => r x.1.1 x.2) := by
    apply D.pull (B:=A.up.up) (r:=fun x => (x.1.1,x.2)) d
    intro t ht
    rcases ht with rfl|⟨x,hx,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,.inr ⟨x,hx,rfl⟩,rfl⟩
  have u := d.and (D.all (r:=fun x : Γ × M.obj => fun z => r x.1 z → z=x.2)
    (k.imp ((V.last _).eq (V.last A).up)))
  exact (u.or (D.and hb (D.ex (r:=fun a y => r a y ∧ ∀ z, r a z → z=y) u).neg.up)).congr
    (fun a => (pick_iff _ _ _).symm)

theorem V.pair (hf : V A f) (hg : V A g) :
    V A (fun x => M.pair (f x) (g x)) := by
  apply V.spec (r:=fun a x => ∀ z, M.mem z x ↔ z = f a ∨ z = g a)
  · apply D.all
    exact ((V.last _).mem (V.last _).up).iff (((V.last _).eq hf.up.up).or
      ((V.last _).eq hg.up.up))
  · intro a x
    exact ⟨fun h => M.ext _ _ fun z => (h z).trans (M.pair_spec _ _ _).symm,
      by rintro rfl; exact M.pair_spec _ _⟩

theorem V.ord (hf : V A f) (hg : V A g) :
    V A (fun x => M.ordered (f x) (g x)) := (hf.pair hf).pair (hf.pair hg)
theorem V.su (hf : V A f) : V A (fun x => M.sUnion (f x)) := by
  apply V.spec (r:=fun a x => ∀ z, M.mem z x ↔ ∃ b, M.mem b (f a) ∧ M.mem z b)
  · apply D.all
    apply D.iff ((V.last _).mem (V.last _).up)
    apply D.ex
    exact ((V.last _).mem hf.up.up.up).and ((V.last _).up.mem (V.last _))
  · intro a x
    exact ⟨fun h => M.ext _ _ fun z => (h z).trans (M.union_spec _ _).symm,
      by rintro rfl; exact M.union_spec _⟩

theorem V.rd (hf : V A f) (hg : V A g) : V A (fun x => read M (f x) (g x)) :=
  V.pick (r:=fun a t => M.atPair (f a) (g a) t) (V.const _)
    ((hg.up.ord (V.last _)).mem hf.up)

def Num (A : Ctx M Γ) (i : Γ → N M) := V A (fun a => (i a).v)
theorem N.ext {x y : N M} (h : x.v = y.v) : x = y := by cases x; cases y; congr
theorem asN_v (x : N M) : asN M x.v = x := by
  unfold asN; split
  · rfl
  · exact False.elim (by apply ‹¬ M.mem x.v M.omega›; exact x.ok)

theorem V.ite (h : D A p) (u : V A f) (v : V A g) [DecidablePred p] :
    V A (fun a => if p a then f a else g a) := by
  exact ((h.up.and u).or (h.neg.up.and v)).congr fun a => by
    by_cases e : p a.1 <;> simp [e]

theorem Num.norm (h : V A f) : Num A (fun a => asN M (f a)) := by
  have k := V.ite (h.mem (V.const M.omega)) h (V.const M.empty)
  suffices (fun a => (asN M (f a)).v) = (fun a => if M.mem (f a) M.omega then f a else M.empty)
    from by unfold Num; rw [this]; exact k
  funext a; unfold asN; split <;> rfl

theorem Num.up (u : Num A i) : Num A.up (fun a => i a.1) := V.up u
theorem Num.const (n : N M) : Num A (fun _ => n) := V.const _
theorem Num.v (u : Num A i) : V A (fun a => (i a).v) := u
theorem Num.s (u : Num A i) : Num A (fun a => S (i a)) :=
  (u.v.pair (u.v.pair u.v)).su
theorem Num.eq (u : Num A i) (v : Num A j) : D A (fun a => i a = j a) :=
  (u.v.eq v.v).congr fun _ => ⟨N.ext,fun h => congrArg N.v h⟩
theorem Num.lt (u : Num A i) (v : Num A j) : D A (fun a => i a < j a) :=
  u.v.mem v.v
theorem Num.le (u : Num A i) (v : Num A j) : D A (fun a => i a ≤ j a) :=
  (u.eq v).or (u.lt v)
theorem Num.val (u : V A f) (v : Num A i) : Num A (fun a => IU823FO.val M (f a) (i a)) :=
  Num.norm (u.rd v.v)

theorem D.allN {r : Γ → N M → Prop}
    (d : D A.up (fun x => r x.1 (asN M x.2))) : D A (fun x => ∀ n, r x n) :=
  (D.all (r:=fun a x => r a (asN M x)) d).congr fun a =>
    ⟨fun h n => by simpa only [asN_v] using h n.v,fun h _ => h _⟩
theorem D.exN {r : Γ → N M → Prop}
    (d : D A.up (fun x => r x.1 (asN M x.2))) : D A (fun x => ∃ n, r x n) :=
  (D.ex (r:=fun a x => r a (asN M x)) d).congr fun a =>
    ⟨fun ⟨x,h⟩ => ⟨_,h⟩,fun ⟨n,h⟩ => ⟨n.v,by rwa [asN_v]⟩⟩

theorem D.ind {r : N M → Prop}
    (d : D (base M) (fun x => r (asN M x)))
    (b : r 0) (s : ∀ n, r n → r (S n)) (n : N M) : r n := by
  obtain ⟨a,h⟩ := sep M.omega d
  have e (i : N M) : M.mem i.v a ↔ r i := by rw [h,asN_v,and_iff_right i.ok]
  exact (e _).mp (M.infinity.2 a ⟨(e 0).mpr b,fun x hx => by
    let i : N M := ⟨x,((h x).mp hx).1⟩
    exact (e (S i)).mpr (s i ((e i).mp hx))⟩ _ n.ok)
end IU823FO
