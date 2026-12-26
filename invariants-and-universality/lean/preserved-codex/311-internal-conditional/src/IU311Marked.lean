import IU311Boards
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {Γ : Type u} {A : Ctx M Γ} {a b c d e : Γ → M.obj}

theorem vTab {f : Γ → M.obj → M.obj} (ha : V A a)
    (hf : V A.up (fun t => f t.1 t.2)) :
    V A (fun t => tab M (a t) (f t)) := by
  unfold tab
  apply V.pick (V.const _)
  apply D.and (dOn ha.up (V.last _))
  apply D.all
  apply D.imp ((V.last _).mem ha.up.up)
  apply V.eq ((V.last _).up.rd (V.last _))
  apply V.pull (B := A.up.up) (r := fun t => (t.1.1,t.2)) hf
  intro f hf
  rcases hf with rfl | ⟨v,hv,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,.inr ⟨v,hv,rfl⟩,rfl⟩

theorem dInput (ha : V A a) (hb : V A b) :
    D A (fun t => Input M (a t) (b t)) := by unfold Input; obj311

theorem dVector (ha : V A a) (hb : V A b) :
    D A (fun t => Vector M (a t) (b t)) := by unfold Vector; obj311

/-- This is the union of all streams with the given position in their column. -/
def gather (M : Model.{u}) (slots layout x i : M.obj) :=
  cut M (Cantor M) fun r => ∃ j, M.mem j slots ∧
    M.mem i (read M layout j) ∧ read M x j = r
def presented (M : Model.{u}) (n slots layout x : M.obj) :=
  tab M n (gather M slots layout x)

theorem vGather (ha : V A a) (hb : V A b) (hc : V A c) (hd : V A d) :
    V A (fun t => gather M (a t) (b t) (c t) (d t)) := by unfold gather; board311
theorem vPresented (ha : V A a) (hb : V A b) (hc : V A c) (hd : V A d) :
    V A (fun t => presented M (a t) (b t) (c t) (d t)) :=
  vTab ha (vGather hb.up hc.up hd.up (V.last _))

theorem presentation_spec {n slots layout x i r : M.obj}
    (hx : ArrayOn M slots x) (hi : M.mem i n) :
    M.mem r (read M (presented M n slots layout x) i) ↔
      ∃ j, M.mem j slots ∧ M.mem i (read M layout j) ∧ read M x j = r := by
  have ht := tab_spec n (f := gather M slots layout x)
    (vGather (V.const _) (V.const _) (V.const _) (V.root M))
  rw [presented, ht.2 i hi, gather, mem_cut _ (by board311)]
  exact ⟨And.right,fun h => ⟨by obtain ⟨j,hj,_,rfl⟩ := h; exact hx.2 j hj,h⟩⟩

def observed (M : Model.{u}) (n H slots layout x : M.obj) :=
  if Input M n (presented M n slots layout x) then read M H (presented M n slots layout x)
  else M.empty

theorem vObserved (ha : V A a) (hb : V A b) (hc : V A c) (hd : V A d) (he : V A e) :
    V A (fun t => observed M (a t) (b t) (c t) (d t) (e t)) :=
  V.ite (dInput ha (vPresented ha hc hd he)) (hb.rd (vPresented ha hc hd he)) (V.const _)

def BoardList (M : Model.{u}) (slots L : M.obj) :=
  On M (Boards M slots) L ∧ ∀ x, ArrayOn M slots x → Xh M (read M L x)

theorem list_on_boards {n H : M.obj} (h : ∀ t, Input M n t → Xh M (read M H t))
    (slots layout : M.obj) :
    ∃ L, BoardList M slots L ∧ ∀ x, ArrayOn M slots x →
      read M L x = observed M n H slots layout x := by
  obtain ⟨L,ho,he⟩ := map_exists (Boards M slots) (f := observed M n H slots layout)
    (vObserved (V.const _) (V.const _) (V.const _) (V.const _) (V.root M))
  have hg (x) (hx : ArrayOn M slots x) := he x ((mem_boards _ _).mpr hx)
  refine ⟨L,⟨ho,fun x hx => ?_⟩,hg⟩
  rw [hg x hx,observed]
  split
  · exact h _ (by assumption)
  · exact empty_Xh M

def PairBound (M : Model.{u}) (a b : M.obj) :=
  M.power (M.power (plusSet M a b))

theorem pair_mem {a b x y : M.obj} (hx : M.mem x a) (hy : M.mem y b) :
    M.mem (M.ordered x y) (PairBound M a b) := by
  have l := (plus_mem M a b x).mpr (.inl hx)
  have r := (plus_mem M a b y).mpr (.inr hy)
  apply (M.power_spec _ _).mpr
  intro t ht
  rcases (M.pair_spec _ _ _).mp ht with rfl | rfl <;>
    apply (M.power_spec _ _).mpr <;> intro z hz <;>
    rcases (M.pair_spec _ _ _).mp hz with rfl | rfl <;> assumption

def EnumTest (M : Model.{u}) (slots u L t : M.obj) :=
  ∃ x p, t = M.ordered x p ∧ Fits M slots u x ∧ Pad M p ∧ Ranges M p (read M L x)

theorem enum_definable (slots u L : M.obj) : D (base M) (EnumTest M slots u L) := by
  unfold EnumTest
  board311

def enumerators (M : Model.{u}) (slots u L : M.obj) :=
  cut M (PairBound M (Boards M slots) (Pads M)) (EnumTest M slots u L)

theorem enum_spec (slots u L t : M.obj) :
    M.mem t (enumerators M slots u L) ↔ EnumTest M slots u L t := by
  rw [enumerators,mem_cut _ (enum_definable _ _ _)]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,p,rfl,hx,hp,_⟩ := h
  exact pair_mem ((mem_boards _ _).mpr hx.1) ((mem_pads _ _).mpr hp)

theorem enum_pair (slots u L x p : M.obj) :
    M.atPair (enumerators M slots u L) x p ↔
    Fits M slots u x ∧ Pad M p ∧ Ranges M p (read M L x) := by
  rw [Sets.atPair,enum_spec]
  constructor
  · rintro ⟨y,q,h,he⟩
    obtain ⟨rfl,rfl⟩ := op_inj h
    exact he
  · exact fun h => ⟨x,p,rfl,h⟩

theorem enum_total {slots u L : M.obj} (h : BoardList M slots L) :
    ∀ x, Fits M slots u x → ∃ p, M.atPair (enumerators M slots u L) x p := by
  intro x hx
  obtain ⟨p,hp⟩ := h.2 _ hx.1
  exact ⟨p,(enum_pair _ _ _ _ _).mpr ⟨hx,hp⟩⟩

theorem enum_formula (slots u L : M.obj) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ t,
      φ.holds M.mem (push t s) ↔ M.mem t (enumerators M slots u L) := by
  obtain ⟨φ,s,h⟩ := (enum_definable slots u L).formula
  exact ⟨φ,s,fun t => (h t).trans (enum_spec _ _ _ _).symm⟩

end IU311Internal
