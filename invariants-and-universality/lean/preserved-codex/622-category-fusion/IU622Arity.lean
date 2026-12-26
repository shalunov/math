import IU622CodeChoice
open IU16410 IU823FO Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622F
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

def Signal (a : Real M) (j w : N M) := M.mem (cp j w).v a.v

def DenseAt (m : N M) (a : Real M) :=
  ∀ j v : N M, ∃ w, Signal a j w ∧ ∀ i, i < S m → Pre (look v i) (look w i)

def Covers (M : Model.{u}) (C : M.obj) (m : N M) (R : M.obj → M.obj → Prop) (a : Real M) :=
  DenseAt m a ∧ ∀ x y, (native M).Map x m.v C → M.mem y C → R x y →
    ∃ j, ∀ w, Signal a j w → ¬Rect M m x y w

/-- A witness is a real of the model coding a sequence of dense open sets
whose intersection misses the relation on the finite product chart. -/
def Small (M : Model.{u}) (C : M.obj) (m : N M) (R : M.obj → M.obj → Prop) :=
  ∃ a : Real M, Covers M C m R a

def SmallSet (M : Model.{u}) (C : M.obj) (m : N M) (R : M.obj) :=
  Small M C m (fun x y => M.atPair R x y)

def chart (M : Model.{u}) (H : M.obj) (m : N M) (x y : M.obj) :=
  M.atPair H m.v (M.ordered x y)

theorem map_d {a : Γ → M.obj} (hf : V A f) (ha : V A a) (hg : V A g) :
    D A (fun s => (native M).Map (f s) (a s) (g s)) := by
  change D A (fun s => (∀ t, M.mem t (f s) → ∃ x, M.mem x (a s) ∧
    t = M.ordered x (read M (f s) x)) ∧ ∀ x, M.mem x (a s) →
      M.mem (read M (f s) x) (g s) ∧ M.mem (M.ordered x (read M (f s) x)) (f s))
  fo

theorem rect_d {x y : Γ → M.obj} (hi : Num A i) (hx : V A x) (hy : V A y) (hj : Num A j) :
    D A (fun s => Rect M (i s) (x s) (y s) (j s)) := by
  unfold Rect Fits; fw

theorem chart_pred (C H : M.obj) :
    RealPred M (fun m a => Covers M C m (chart M H m) a) := by
  intro Γ A i x ni hx
  unfold Covers DenseAt Signal chart Sets.atPair
  repeat' first | with_reducible apply rect_d | with_reducible apply map_d | fo7
  · exact hx.up.up.up
  · exact hx.up.up.up.up

theorem nat_pair_bound (a b : N M) : M.mem (M.ordered a.v b.v) (M.power (M.power M.omega)) := by
  apply (M.power_spec _ _).mpr
  intro s hs
  apply (M.power_spec _ _).mpr
  intro t ht
  rcases (M.pair_spec _ _ _).mp hs with rfl|rfl <;>
    rcases (M.pair_spec _ _ _).mp ht with rfl|rfl <;> first | exact a.ok | exact b.ok

theorem table_choice (ad : AD M) {C H : M.obj}
    (h : ∀ m : N M, Small M C m (chart M H m)) :
    ∃ W, Dense (M:=M) W ∧ ∀ m : N M, ∀ x y, (native M).Map x m.v C → M.mem y C →
      chart M H m x y → ∃ j, ∀ w, Cell W m j w → ¬ Rect M m x y w := by
  obtain ⟨s,u⟩ := code_choice ad (chart_pred C H) h
  let p := fun z => ∃ m j w : N M, z = M.ordered (cp m j).v w.v ∧ Signal (chooser M s m) j w
  have d : D (base M) p := by
    unfold p Signal
    repeat' first | with_reducible apply RV.v | with_reducible apply rvChooser | fo2
  obtain ⟨W,hW⟩ := sep (M.power (M.power M.omega)) d
  have e : ∀ m j w : N M, Cell W m j w ↔ Signal (chooser M s m) j w := by
    intro m j w
    constructor
    · intro g
      obtain ⟨_,m',j',w',q,k⟩ := (hW _).mp g
      obtain ⟨e₁,e₂⟩ := op_inj q
      obtain ⟨rfl,rfl⟩ := cp_inj (N.ext e₁)
      have ww : w = w' := N.ext e₂
      subst w'
      exact k
    · exact fun t => (hW _).mpr ⟨nat_pair_bound _ _,m,j,w,rfl,t⟩
  refine ⟨W,?_,?_⟩
  · intro m j v
    obtain ⟨w,o,k⟩ := (u m).1 j v
    exact ⟨w,(e _ _ _).mpr o,k⟩
  · intro m x y hx hy t
    obtain ⟨j,k⟩ := (u m).2 x y hx hy t
    exact ⟨j,fun w a => k w ((e _ _ _).mp a)⟩

/-- Residual generic category law for the §6.1.1 owner. The family is the
actual internal map F on a well-order I, and the result concerns its
actual internal union, restricted to the product chart. -/
def OrderedUnions (M : Model.{u}) (C : M.obj) : Prop :=
  ∀ (m : N M) (B W I F R : M.obj), IU622.WellOrders (native M) W I →
    (native M).Map F I (M.power B) →
    (∀ S', M.mem S' R ↔ ∃ t, M.mem t I ∧ read M F t = S') →
    (∀ i, M.mem i I → SmallSet M C m (read M F i)) → SmallSet M C m (M.sUnion R)

theorem small_congr {C : M.obj} {m : N M} {R S : M.obj → M.obj → Prop}
    (e : ∀ x y, R x y → S x y) (h : Small M C m S) : Small M C m R := by
  obtain ⟨a,d,k⟩ := h
  exact ⟨a,d,fun x y hx hy t => k x y hx hy (e x y t)⟩

def fiber (M : Model.{u}) (G p x y : M.obj) := M.atPair G p (M.ordered x y)

theorem ordered_step {C G H p I B : M.obj} {m : N M} (ord : OrderedUnions M C)
    (step : IU622.UnionStep (native M) G H p I B)
    (h : ∀ t, M.mem t I → Small M C m (fiber M G (M.ordered p t))) :
    Small M C m (fiber M H p) := by
  obtain ⟨W,F,R,wo,map,slices,ran,union⟩ := step
  apply small_congr (S:=fun x y => M.atPair (M.sUnion R) x y) (fun x y => (union (M.ordered x y)).mpr)
  apply ord m B W I F R wo map ran
  intro i hi
  exact small_congr (fun x y => (slices i hi (M.ordered x y)).mp) (h i hi)

/-- Exact bottom-section regularity statement over arbitrary internal
incidence tables, with an internal injection witnessing countability. -/
def CountableKU (M : Model.{u}) (C : M.obj) : Prop :=
  ∀ (m : N M) (G p : M.obj),
    (∀ x, (native M).Map x m.v C → ∃ B, (native M).AtMost B M.omega ∧
      ∀ y, M.mem y B ↔ fiber M G p x y) → Small M C m (fiber M G p)

variable {u : IU622.Mode}

theorem four_unions (L : IU622.Data (native M) u) (ad : AD M)
    (ord : OrderedUnions M L.C) (ku : CountableKU M L.C) :
    ∃ W, AvoidanceCode L W := by
  obtain ⟨G,T,A,N',H,_,eq,steps⟩ := L.wellordered_aggregation (zf M)
  have all : ∀ m : N M, Small M L.C m (chart M H m) := by
    intro m
    obtain ⟨fi,si⟩ := steps m.v m.ok
    apply ordered_step ord fi
    intro i hi
    obtain ⟨fn,sn⟩ := si i hi
    apply ordered_step ord fn
    intro n hn
    obtain ⟨S',U,_,_,fa,sa⟩ := sn n hn
    apply ordered_step ord fa
    intro a ha
    obtain ⟨ft,st⟩ := sa a ha
    apply ordered_step ord ft
    intro t ht
    exact ku m G (IU622.entry (native M) m.v i n a t) (fun x hx => st t x ht hx)
  obtain ⟨W,d,h⟩ := table_choice ad all
  exact ⟨W,d,fun m x y hx hy b => h m x y hx hy ((eq _ _ _).mpr b)⟩

end IU622F
