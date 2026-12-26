import Graph224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

def tape (M : Model.{u}) (x : M.obj) : Real M :=
  if h : M.mem x (M.power M.omega) then ⟨x,(M.power_spec _ _).mp h⟩
  else ⟨M.empty,fun t h => (M.empty_spec t h).elim⟩

theorem tape_val (x : Real M) : tape M x.v = x :=
  dite_eq_left ((M.power_spec _ _).mpr x.sub)

def projection (M : Model.{u}) :=
  graph M (M.power M.omega) (fun x => degree (tape M x))

def degrees (M : Model.{u}) :=
  onSet M (M.power (M.power M.omega)) fun d => ∃ x, M.atPair (projection M) x d

def below (M : Model.{u}) (e : M.obj) :=
  onSet M (degrees M) fun d => ∃ x y, M.atPair (projection M) x d ∧
    M.atPair (projection M) y e ∧ TLe (tape M x) (tape M y)

def order (M : Model.{u}) := graph M (degrees M) (below M)

variable [Logic M] {Γ : Type u} {A : Ctx M Γ}

theorem setV (X : M.obj) {p : Γ → M.obj → Prop}
    (d : D A.up.up (fun a => p a.1.1 a.2)) : V A (fun a => onSet M X (p a)) :=
  Logic.sel (r:=fun a b => ∀ x, M.mem x b ↔ M.mem x X ∧ p a x) (Logic.fixed _)
    (Logic.all (Logic.iff (Logic.mem (Logic.last _) (Logic.lift (Logic.last _)))
      (Logic.both (Logic.mem (Logic.last _) (Logic.fixed _)) d)))

theorem tapeV {f : Γ → M.obj} (h : V A f) : V A (fun a => (tape M (f a)).v) := by
  have e (x : M.obj) : (tape M x).v = if M.mem x (M.power M.omega) then x else M.empty := by
    unfold tape
    split <;> rfl
  simp only [e]
  exact Logic.branch (Logic.mem h (Logic.fixed _)) h (Logic.fixed _)

variable [Computation M]

theorem quotient_graph (t : M.obj) :
    M.mem t (projection M) ↔ ∃ r : Real M, t = M.ordered r.v (degree r) := by
  rw [projection, graph_iff _ (Computation.deg (f := fun x => tape M x) (tapeV Logic.root))]
  constructor
  · rintro ⟨x,hx,rfl⟩
    let r : Real M := ⟨x,(M.power_spec _ _).mp hx⟩
    exact ⟨r,congrArg (M.ordered x) (congrArg degree (tape_val r))⟩
  · rintro ⟨r,rfl⟩
    exact ⟨r.v,(M.power_spec _ _).mpr r.sub,by rw [tape_val]⟩

theorem deg_mem (d : M.obj) : M.mem d (degrees M) ↔ ∃ r : Real M, d = degree r := by
  rw [degrees,on_iff _ (p:=fun d => ∃ x, M.atPair (projection M) x d) (by
    unfold Sets.atPair; code224)]
  constructor
  · rintro ⟨_,x,h⟩
    obtain ⟨r,e⟩ := (quotient_graph _).mp h
    exact ⟨r,(Logic.op e).2⟩
  · rintro ⟨r,rfl⟩
    refine ⟨(M.power_spec _ _).mpr ?_,r.v,(quotient_graph _).mpr ⟨r,rfl⟩⟩
    intro z hz
    obtain ⟨y,rfl,_⟩ := (Computation.spec r z).mp hz
    exact (M.power_spec _ _).mpr y.sub

theorem order_read (r s : Real M) :
    M.mem (degree r) (read M (order M) (degree s)) ↔ TLe r s := by
  have h {X : Type u} (A : Ctx M X) {d e : X → M.obj} (hd : V A d) (he : V A e) :
      D A fun a => ∃ x y, M.atPair (projection M) x (d a) ∧
        M.atPair (projection M) y (e a) ∧ TLe (tape M x) (tape M y) := by
    unfold Sets.atPair
    apply Logic.ex; apply Logic.ex; apply Logic.both
    · code224
    apply Logic.both
    · code224
    exact Computation.le (A:=A.up.up) (f:=fun a => tape M a.1.2) (g:=fun a => tape M a.2)
      (tapeV (Logic.lift (Logic.last _))) (tapeV (Logic.last _))
  have v : V (base M) (below M) := by
    unfold below
    apply setV
    exact h _ (Logic.last _) (Logic.lift (Logic.lift Logic.root))
  rw [order,lookup v ((deg_mem _).mpr ⟨s,rfl⟩),below]
  have d' := h (base M) Logic.root (Logic.fixed (degree s))
  rw [on_iff _ d', and_iff_right ((deg_mem _).mpr ⟨r,rfl⟩)]
  constructor
  · rintro ⟨x,y,hx,hy,l⟩
    obtain ⟨a,ea⟩ := (quotient_graph _).mp hx
    obtain ⟨b,eb⟩ := (quotient_graph _).mp hy
    rw [(Logic.op ea).1,(Logic.op eb).1,tape_val,tape_val] at l
    exact Computation.trans ((Computation.eq _ _).mp (Logic.op ea).2).1
      (Computation.trans l ((Computation.eq _ _).mp (Logic.op eb).2).2)
  · intro h
    exact ⟨r.v,s.v,(quotient_graph _).mpr ⟨r,rfl⟩,(quotient_graph _).mpr ⟨s,rfl⟩,
      by rwa [tape_val,tape_val]⟩

end IU224
