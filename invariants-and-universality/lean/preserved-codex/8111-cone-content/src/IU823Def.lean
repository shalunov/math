import IU823Sem
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500

structure Ctx (M : Model.{u}) (Γ : Type u) where
  var : (Γ → M.obj) → Prop
  param : ∀ c, var fun _ => c

variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

def Ctx.up (A : Ctx M Γ) : Ctx M (Γ × M.obj) where
  var t := t = Prod.snd ∨ ∃ r, A.var r ∧ t = fun a => r a.1
  param c := .inr ⟨_,A.param c,rfl⟩

def D (A : Ctx M Γ) (p : Γ → Prop) :=
  ∃ l : List (Γ → M.obj), (∀ t ∈ l, A.var t) ∧
    ∀ {Θ : Type u} (r : Θ → Γ) (s : Nat → Θ → M.obj), (∀ t ∈ l, ∃ i, s i = fun a => t (r a)) →
      ∃ φ : Formula, ∀ a, φ.holds M.mem (fun i => s i a) ↔ p (r a)

def Ctx.Map (B : Ctx M Δ) (A : Ctx M Γ) (r : Δ → Γ) :=
  ∀ f, A.var f → B.var (fun b => f (r b))

theorem D.pull {r : Δ → Γ} (h : D A p) (u : B.Map A r) :
    D B (fun b => p (r b)) := by
  obtain ⟨l,e,d⟩ := h
  let v := fun f : Γ → M.obj => fun b => f (r b)
  refine ⟨l.map v,?_,fun {Θ} u s hs => ?_⟩
  · intro t ht
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
    exact u _ (e _ hf)
  exact d (fun a => r (u a)) s fun t ht => hs _ (List.mem_map.mpr ⟨t,ht,rfl⟩)

theorem D.imp (u : D A p) (v : D A q) : D A (fun a => p a → q a) := by
  obtain ⟨l,h,k⟩ := u
  obtain ⟨m,i,j⟩ := v
  refine ⟨l++m,fun t ht => (List.mem_append.mp ht).elim (h t) (i t),fun {Θ} u s hs => ?_⟩
  obtain ⟨a,ea⟩ := k u s (fun t ht => hs _ (List.mem_append.mpr (.inl ht)))
  obtain ⟨b,eb⟩ := j u s (fun t ht => hs _ (List.mem_append.mpr (.inr ht)))
  exact ⟨.imp a b,fun x => by rw [Formula.holds,ea,eb]⟩
theorem D.congr (h : D A p) (e : ∀ a, p a ↔ q a) : D A q :=
  (show p = q from funext fun x => propext (e x)) ▸ h

theorem D.no (A : Ctx M Γ) : D A (fun _ => False) :=
  ⟨[],by simp,fun _ _ _ => ⟨.bot,fun _ => Iff.rfl⟩⟩

theorem D.neg (u : D A p) : D A (fun a => ¬ p a) := u.imp (D.no A)
theorem D.and (u : D A p) (v : D A q) : D A (fun a => p a ∧ q a) :=
  (u.imp v.neg).neg.congr fun _ => by simp
theorem D.or (u : D A p) (v : D A q) : D A (fun a => p a ∨ q a) :=
  (u.neg.imp v).congr fun a => by by_cases h : p a <;> simp [h]
theorem D.iff (u : D A p) (v : D A q) : D A (fun a => p a ↔ q a) :=
  ((u.imp v).and (v.imp u)).congr fun _ => iff_iff_implies_and_implies.symm

theorem D.all {r : Γ → M.obj → Prop} (u : D A.up (fun a => r a.1 a.2)) :
    D A (fun a => ∀ y, r a y) := by
  obtain ⟨l,h,d⟩ := u
  let v := fun f : Γ × M.obj → M.obj => fun a => f (a,M.empty)
  refine ⟨l.map v,?_,fun {Θ} u s hs => ?_⟩
  · intro t ht
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
    rcases h _ hf with rfl|⟨x,hx,rfl⟩
    · exact A.param _
    · exact hx
  let ss := push (Prod.snd : Θ × M.obj → M.obj) (fun i a => s i a.1)
  obtain ⟨p,hp⟩ := d (fun a : Θ × M.obj => (u a.1,a.2)) ss (by
    intro t ht
    obtain ⟨i,hi⟩ := hs _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    rcases h t ht with rfl|⟨x,hx,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨i+1,show (fun a : Θ × M.obj => s i a.1) = _ by rw [hi]⟩)
  refine ⟨.all p,fun a => ?_⟩
  rw [Formula.holds]
  apply forall_congr'
  intro x
  rw [show push x (fun i => s i a) = (fun i => ss i (a,x)) from
    funext (fun i => by cases i <;> rfl)]
  exact hp (a,x)
theorem D.ex {r : Γ → M.obj → Prop} (u : D A.up (fun a => r a.1 a.2)) :
    D A (fun a => ∃ y, r a y) :=
  (D.all (r:=fun a y => ¬ r a y) u.neg).neg.congr fun _ => by simp


theorem D.up (h : D A p) : D A.up (fun a => p a.1) :=
  h.pull (r:=Prod.fst) (fun f hf => .inr ⟨f,hf,rfl⟩)

theorem D.atom (h : A.var f) (k : A.var g) :
    D A (fun a => f a = g a) ∧ D A (fun a => M.mem (f a) (g a)) := by
  have hh : ∀ t ∈ [f,g], A.var t := by
    intro t ht; simp at ht; rcases ht with rfl|rfl <;> assumption
  constructor <;> refine ⟨[f,g],hh,fun {Θ} r s hs => ?_⟩ <;>
    obtain ⟨i,e⟩ := hs f (by simp) <;> obtain ⟨j,d⟩ := hs g (by simp)
  · exact ⟨.eq i j,fun _ => by simp only [Formula.holds,e,d]⟩
  · exact ⟨.mem i j,fun _ => by simp only [Formula.holds,e,d]⟩

def V (A : Ctx M Γ) (f : Γ → M.obj) := D A.up (fun a => a.2 = f a.1)

theorem V.var (h : A.var f) : V A f :=
  (D.atom (A:=A.up) (f:=Prod.snd) (.inl rfl) (.inr ⟨f,h,rfl⟩)).1
theorem V.const (c : M.obj) : V A (fun _ => c) := V.var (A.param _)
theorem V.last (A : Ctx M Γ) : V A.up Prod.snd := V.var (.inl rfl)
theorem V.pull {r : Δ → Γ} (h : V A f) (u : B.Map A r) :
    V B (fun b => f (r b)) := by
  apply D.pull (r:=fun t : Δ × M.obj => (r t.1,t.2)) h
  intro t ht
  rcases ht with rfl|⟨x,hx,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,u _ hx,rfl⟩
theorem V.up (h : V A f) : V A.up (fun a => f a.1) :=
  h.pull (r:=Prod.fst) (fun f hf => .inr ⟨f,hf,rfl⟩)
theorem V.eq (h : V A f) (k : V A g) : D A (fun a => f a = g a) :=
  (D.ex (r:=fun a x => x = f a ∧ x = g a) (D.and h k)).congr fun _ => by simp
theorem V.mem (h : V A f) (k : V A g) : D A (fun a => M.mem (f a) (g a)) := by
  have m := (D.atom (A:=A.up.up) (f:=fun a => a.1.2) (g:=Prod.snd)
    (.inr ⟨Prod.snd,.inl rfl,rfl⟩) (.inl rfl)).2
  have j := D.ex (r:=fun a : Γ × M.obj => fun y => y = g a.1 ∧ M.mem a.2 y)
    (D.and k.up m)
  exact (D.ex (r:=fun a x => x = f a ∧ ∃ y, y = g a ∧ M.mem x y)
    (D.and h j)).congr fun _ => by simp
theorem V.spec {r : Γ → M.obj → Prop} (d : D A.up (fun a => r a.1 a.2))
    (e : ∀ a x, r a x ↔ x = f a) : V A f := d.congr (fun a => e a.1 a.2)

def base (M : Model.{u}) : Ctx M M.obj where
  var t := t = id ∨ ∃ a, t = fun _ => a
  param _c := .inr ⟨_,rfl⟩

theorem extract (l : List (M.obj → M.obj)) (hl : ∀ t ∈ l, (base M).var t) :
    ∃ s : Nat → M.obj, ∀ t ∈ l, ∃ i, (fun a => push a s i) = t := by
  induction l with
  | nil => exact ⟨fun _ => M.empty,by simp⟩
  | cons t l ih =>
    obtain ⟨s,hs⟩ := ih (fun _ h => hl _ (List.mem_cons_of_mem _ h))
    rcases hl t (by simp) with rfl|⟨c,rfl⟩
    · exact ⟨s,fun x hx => (List.mem_cons.mp hx).elim
        (fun h => ⟨0,h.symm⟩) (hs _)⟩
    · refine ⟨push c s,fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl|h
      · exact ⟨1,rfl⟩
      obtain ⟨i,hi⟩ := hs x h
      cases i with
      | zero => exact ⟨0,hi⟩
      | succ i => exact ⟨i+2,hi⟩

theorem sep (a : M.obj) {p : M.obj → Prop} (d : D (base M) p) :
    ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ p x := by
  obtain ⟨l,h,e⟩ := d
  obtain ⟨s,hs⟩ := extract l h
  obtain ⟨φ,hφ⟩ := e id (fun i x => push x s i) hs
  obtain ⟨b,hb⟩ := M.separation φ s a
  exact ⟨b,fun x => (hb x).trans (and_congr_right fun _ => hφ x)⟩

theorem replace (a : M.obj) {f : M.obj → M.obj} (d : V (base M) f) :
    ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ y = f x := by
  obtain ⟨l,h,e⟩ := d
  let v := fun t : M.obj × M.obj → M.obj => fun a => t (a,M.empty)
  obtain ⟨s,hs⟩ := extract (M:=M) (l.map v) (by
    intro t ht
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
    rcases h _ hg with rfl|⟨f,hf,rfl⟩
    · exact (base M).param _
    · exact hf)
  obtain ⟨φ,hφ⟩ := e id (fun i x => push x.2 (push x.1 s) i) (by
    intro t ht
    obtain ⟨i,hi⟩ := hs _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    rcases h _ ht with rfl|⟨g,hg,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨i+1,funext (fun x => congrFun hi x.1)⟩)
  have spec (x y : M.obj) : φ.holds M.mem (push y (push x s)) ↔ y = f x := hφ (x,y)
  obtain ⟨b,hb⟩ := M.replacement φ s a (fun x _ =>
    ⟨f x,(spec _ _).mpr rfl,fun y => (spec _ _).mp⟩)
  exact ⟨b,fun y => (hb y).trans (exists_congr fun x =>
    and_congr_right fun _ => spec x y)⟩

end IU823FO
