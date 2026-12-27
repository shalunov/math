import Closure1795

/-! A compositional criterion for internal graph construction. The
environment relation records the ordinary value of each bound variable. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}

def bind (m : Interpretation G κ θ) (R : Env B → A → Prop) (l : Env B) (w : S.{u} × A) :=
  ∃ a r, l = a :: r ∧ Own M r ∧ Full.Ref m a w.1 ∧ R r w.2

def T (_c : Frame V m) (R : Env B → A → Prop) (x : A → S.{u}) :=
  ∃ f : Val B, Own M f ∧ ∀ l, Own M l → ∀ w, R l w → Full.Ref m (f l) (x w)

def D (_c : Frame V m) (R : Env B → A → Prop) (p : A → Prop) :=
  ∃ f : Test B, Own M f ∧ ∀ l, Own M l → ∀ w, R l w → (G.holds (f l) ↔ p w)

theorem var (c : Frame V m) {A : Type (u+2)} {R : Env B → A → Prop} :
    T c (bind m R) Prod.fst := by
  refine ⟨hd,c.ops.head,?_⟩
  rintro _ _ _ ⟨_,_,rfl,_,h,_⟩
  exact h

theorem T.wk (h : T c R x) : T c (bind m R) (fun w => x w.2) := by
  obtain ⟨f,hf,g⟩ := h
  refine ⟨_,c.ops.wk _ hf,?_⟩
  rintro _ _ _ ⟨_,_,rfl,u,_,v⟩
  exact g _ u _ v

theorem con (c : Frame V m) {a : S.{u}} (ha : a ∈ V) : T c R (fun _ => a) := by
  obtain ⟨x,hx⟩ := c.name ha
  exact ⟨_,c.ops.con _ hx.choose,fun _ _ _ _ => hx⟩

theorem T.pair (h : T c R x) (k : T c R y) : T c R (fun w => pairSet (x w) (y w)) := by
  obtain ⟨f,hf,g⟩ := h
  obtain ⟨a,ha,b⟩ := k
  exact ⟨_,c.ops.pair _ hf _ ha,fun _ u _ v => pairRef (g _ u _ v) (b _ u _ v)⟩

theorem T.mem (h : T c R x) (k : T c R y) : D c R (fun w => x w ∈ y w) := by
  obtain ⟨f,hf,g⟩ := h
  obtain ⟨a,ha,b⟩ := k
  exact ⟨_,c.ops.mem _ hf _ ha,fun _ u _ v => Full.member m (g _ u _ v) (b _ u _ v)⟩

theorem T.eq (h : T c R x) (k : T c R y) : D c R (fun w => (x w).Equiv (y w)) := by
  obtain ⟨f,hf,g⟩ := h
  obtain ⟨a,ha,b⟩ := k
  exact ⟨_,c.ops.eq _ hf _ ha,fun _ u _ v => eqRef (g _ u _ v) (b _ u _ v)⟩

theorem T.edge (h : T c R z) (a : T c R x) (b : T c R y) :
    D c R (fun w => pairSet (x w) (y w) ∈ z w) := (a.pair b).mem h

theorem D.and (h : D c R p) (k : D c R q) : D c R (fun w => p w ∧ q w) := by
  obtain ⟨f,hf,g⟩ := h
  obtain ⟨a,ha,b⟩ := k
  exact ⟨_,c.ops.both _ hf _ ha,fun _ u _ v => G.inf.trans (and_congr (g _ u _ v) (b _ u _ v))⟩

theorem D.neg (h : D c R p) : D c R (fun w => ¬p w) := by
  obtain ⟨f,hf,g⟩ := h
  exact ⟨_,(c.ops.neg _ hf).1,fun _ u _ v =>
    ((c.ops.neg _ hf).2 _ u G).trans (not_congr (g _ u _ v))⟩

theorem D.iff (h : D c R p) (e : ∀ w, p w ↔ q w) : D c R q := by
  obtain ⟨f,hf,g⟩ := h
  exact ⟨_,hf,fun _ u _ v => (g _ u _ v).trans (e _)⟩

theorem D.imp (h : D c R p) (k : D c R q) : D c R (fun w => p w → q w) :=
  (h.and k.neg).neg.iff fun _ => by simp

theorem D.bi (h : D c R p) (k : D c R q) : D c R (fun w => p w ↔ q w) :=
  ((h.imp k).and (k.imp h)).iff fun _ => iff_iff_implies_and_implies.symm

theorem D.existsV {r : S.{u} × A → Prop} (h : D c (bind m R) r) :
    D c R (fun w => ∃ a ∈ V, r (a,w)) := by
  obtain ⟨f,hf,g⟩ := h
  refine ⟨_,(c.ops.ex _ hf).1,fun l u w v => ((c.ops.ex _ hf).2 _ u G).trans ?_⟩
  constructor
  · rintro ⟨a,ha,h⟩
    have t := Full.ref m ha
    exact ⟨_,c.inside t,(g _ (c.ops.cons _ ha _ u) (_,w) ⟨a,l,rfl,u,t,v⟩).mp h⟩
  · rintro ⟨a,ha,h⟩
    obtain ⟨x,hx⟩ := c.name ha
    exact ⟨x,hx.choose,(g _ (c.ops.cons _ hx.choose _ u) (a,w) ⟨x,l,rfl,u,hx,v⟩).mpr h⟩

theorem T.some (h : T c R x) {r : S.{u} × A → Prop} (k : D c (bind m R) r) :
    D c R (fun w => ∃ a ∈ x w, r (a,w)) := by
  obtain ⟨f,hf,g⟩ := (((var c).mem h.wk).and k).existsV
  refine ⟨_,hf,fun l u w v => (g _ u _ v).trans ?_⟩
  obtain ⟨_,_,hx⟩ := h
  exact ⟨fun ⟨a,_,hm,hr⟩ => ⟨a,hm,hr⟩,fun ⟨a,hm,hr⟩ =>
    ⟨a,c.down (c.inside (hx _ u _ v)) hm,hm,hr⟩⟩

theorem T.all (h : T c R x) {r : S.{u} × A → Prop} (k : D c (bind m R) r) :
    D c R (fun w => ∀ a ∈ x w, r (a,w)) :=
  (h.some k.neg).neg.iff fun _ => by simp

def init (B : Type u) [CompleteBooleanAlgebra B] (_ : Env B) (_ : ULift.{u+2} Unit) := True

theorem separate (c : Frame V m) {a : S.{u}} (ha : a ∈ V) (p : S.{u} → Prop)
    (h : D c (bind m (init B)) (fun w => p w.1)) :
    ∃ s ∈ V, ∀ z, z ∈ s ↔ z ∈ a ∧ p z := by
  obtain ⟨x,hx⟩ := c.name ha
  obtain ⟨f,hf,g⟩ := h
  obtain ⟨ho,ht⟩ := c.ops.cut _ hx.choose _ hf
  refine ⟨_,c.inside (Full.ref m ho),fun z => ?_⟩
  by_cases hz : z ∈ V
  · obtain ⟨y,hy⟩ := c.name hz
    rw [← Full.member m hy (Full.ref m ho),ht _ hy.choose G,Full.member m hy hx]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨b,hb,e,v⟩
      have h' : Full.Ref m b z := ⟨hb,hy.choose_spec.trans
        ((collapse_eq m.model.founded m.model.ext _ _).mpr (value_eq.mpr e))⟩
      exact (g _ (c.ops.cons _ hb _ c.ops.nil) (z,⟨()⟩) ⟨b,[],rfl,c.ops.nil,h',trivial⟩).mp v
    exact fun h' => ⟨y,hy.choose,reflexive G _,(g _ (c.ops.cons _ hy.choose _ c.ops.nil)
      (z,⟨()⟩) ⟨y,[],rfl,c.ops.nil,hy,trivial⟩).mpr h'⟩
  exact iff_of_false (fun e => hz (c.down (c.inside (Full.ref m ho)) e))
    (fun e => hz (c.down ha e.1))

end IU1795.Ordinary
end
