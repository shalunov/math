import IU632Parts
import IU632Pure

/-! A partial ordinal assignment is its total slot table with κ in the holes.
Each non-κ entry occurs at a unique position. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

def Pattern (n : N M) (κ t : M.obj) := Slot M n (M.succ κ) t ∧
  ∀ i j, M.mem i n.v → M.mem j n.v → read M t i ≠ κ → read M t i = read M t j → i = j

def Tags (n : N M) (κ t y : M.obj) := ∀ α, M.mem α y ↔
  α ≠ κ ∧ ∃ i, M.mem i n.v ∧ read M t i = α

def Hole (n : N M) (κ t i : M.obj) := M.mem i n.v ∧ read M t i = κ

def ThreeHoles (n : N M) (κ t : M.obj) := ∃ i j k,
  Hole n κ t i ∧ Hole n κ t j ∧ Hole n κ t k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

def Fills (n : N M) (κ t u : M.obj) :=
  ∀ i, M.mem i n.v → read M t i = rowValue M κ (read M u i)

def Respects (n : N M) (κ A t u : M.obj) :=
  InjTuple M n (tagged M A κ) u ∧ Fills n κ t u

variable {n : N M} {κ t u y A : M.obj}

theorem rowValue_left (M : Model.{u}) (κ q : M.obj) : rowValue M κ (leftTag M q) = κ := by
  have h : ¬ ∃ α, M.mem α κ ∧ leftTag M q = rightTag M α :=
    fun ⟨α,_,e⟩ => tags_ne M q α e
  rw [rowValue,ite_eq_right h]

theorem Pattern.ord (p : Pattern n κ t) {i : M.obj} (hi : M.mem i n.v)
    (h : read M t i ≠ κ) : M.mem (read M t i) κ :=
  ((mem_succ _ _ _).mp (p.1.entry hi).1).resolve_right h

theorem Respects.free (h : Respects n κ A t u) {i : M.obj} (hi : Hole n κ t i) :
    ∃ q, M.mem q A ∧ read M u i = leftTag M q := by
  have w : Slot M n (tagged M A κ) u := h.1.1
  rcases (mem_tagged _ _ _ _).mp (w.entry hi.1).1 with e|⟨z,hz,p⟩
  · exact e
  have k := h.2 i hi.1
  rw [hi.2,p,rowValue_right hz] at k
  exact (mem_irrefl _ _ (k.symm ▸ hz)).elim

theorem Respects.fixed (h : Respects n κ A t u) {i : M.obj} (hi : M.mem i n.v)
    (e : read M t i ≠ κ) : read M u i = rightTag M (read M t i) := by
  have w : Slot M n (tagged M A κ) u := h.1.1
  have k := h.2 i hi
  rcases (mem_tagged _ _ _ _).mp (w.entry hi).1 with ⟨z,_,p⟩|⟨z,hz,p⟩
  · rw [p,rowValue_left] at k
    exact (e k).elim
  rw [p,rowValue_right hz] at k
  rwa [k]

theorem Tags.subset (h : Tags n κ t y) (p : Pattern n κ t) : sub M.mem y κ := by
  intro α hα
  obtain ⟨ne,i,hi,rfl⟩ := (h _).mp hα
  exact p.ord hi ne

theorem Tags.unique {z : M.obj} (h : Tags n κ t y) (k : Tags n κ t z) : y = z :=
  M.ext _ _ fun i => (h i).trans (k i).symm

theorem inj_mono {S T : M.obj} (h : InjTuple M n S u) (k : sub M.mem S T) :
    InjTuple M n T u := by
  refine ⟨⟨?_,?_⟩,h.2⟩
  · intro z hz
    obtain ⟨i,a,hi,ha,p⟩ := h.1.1 _ hz
    exact ⟨i,a,hi,k _ ha,p⟩
  intro i hi
  obtain ⟨a,⟨ha,e⟩,_⟩ := h.1.2 i hi
  refine ⟨a,⟨k _ ha,e⟩,?_⟩
  exact fun b v => (read_spec h.1 v.2).symm.trans (read_spec h.1 e)

theorem tuple_eq {v S T : M.obj} (h : InjTuple M n S u) (k : InjTuple M n T v)
    (e : ∀ i, M.mem i n.v → read M u i = read M v i) : u = v := by
  have inc {u v S T : M.obj} (a : Slot M n S u) (b : Slot M n T v)
      (f : ∀ i, M.mem i n.v → read M u i = read M v i) : sub M.mem u v := by
    intro z hz
    obtain ⟨i,x,hi,_,opx⟩ := a.1 z hz
    have appx : app M.mem u i x := ⟨z,hz,opx⟩
    rw [(op_iff M _ _ _).mp opx,← read_spec a appx,f i hi]
    exact (b.entry hi).2
  exact M.ext _ _ fun z => ⟨inc h.1 k.1 e z,inc k.1 h.1 (fun i hi => (e i hi).symm) z⟩

theorem tag_sub {B X Y : M.obj} (a : sub M.mem A X) (b : sub M.mem B Y) :
    sub M.mem (tagged M A B) (tagged M X Y) := by
  intro z hz
  rw [mem_tagged] at hz ⊢
  rcases hz with ⟨q,hq,rfl⟩|⟨α,hα,rfl⟩
  · exact .inl ⟨_,a _ hq,rfl⟩
  · exact .inr ⟨_,b _ hα,rfl⟩

theorem realize_tags {B : M.obj} (h : Respects n κ A t u)
    (g : Tags n κ t y) (b : sub M.mem y B) : InjTuple M n (tagged M A B) u := by
  have typed (i) (hi : M.mem i n.v) : M.mem (read M u i) (tagged M A B) := by
    rw [mem_tagged]
    by_cases e : read M t i = κ
    · exact .inl (h.free ⟨hi,e⟩)
    · exact .inr ⟨_,b _ ((g _).mpr ⟨e,i,hi,rfl⟩),h.fixed hi e⟩
  refine ⟨⟨?_,?_⟩,h.1.2⟩
  · intro z hz
    obtain ⟨i,a,hi,_,p⟩ := h.1.1.1 z hz
    have e := read_spec h.1.1 (show app M.mem u i a from ⟨z,hz,p⟩)
    exact ⟨i,a,hi,e ▸ typed i hi,p⟩
  intro i hi
  obtain ⟨a,⟨_,e⟩,_⟩ := h.1.1.2 i hi
  exact ⟨a,⟨read_spec h.1.1 e ▸ typed i hi,e⟩,
    fun _ v => (read_spec h.1.1 v.2).symm.trans (read_spec h.1.1 e)⟩

theorem pattern_exists {B : M.obj} (b : sub M.mem B κ)
    (h : InjTuple M n (tagged M A B) u) :
    ∃ t y, Pattern n κ t ∧ Tags n κ t y ∧ sub M.mem y B ∧ Respects n κ A t u := by
  let f := fun i => rowValue M κ (read M u i)
  have vf : V (base M) f := v_rowValue κ ((V.const u).rd (V.root M))
  obtain ⟨t,ht,ap⟩ := graph_exists_on n.v (B:=fun z => M.mem z (M.succ κ))
    vf (fun i _ => rowValue_mem M _ _)
  have e : Fills n κ t u := fun i hi => read_spec ht (ap i hi)
  have r : Respects n κ A t u :=
    ⟨inj_mono h (tag_sub (fun _ h => h) b),e⟩
  have p : Pattern n κ t := by
    refine ⟨ht,?_⟩
    intro i j hi hj ne eq
    exact h.2 _ _ hi hj ((r.fixed hi ne).trans ((congrArg (rightTag M) eq).trans
      (r.fixed hj (eq ▸ ne)).symm))
  obtain ⟨y,hy⟩ := sep (M:=M) κ (p:=fun α => ∃ i, M.mem i n.v ∧ read M t i = α) (by fo)
  have g : Tags n κ t y := by
    intro α
    rw [hy]
    constructor
    · exact fun w => ⟨fun e => mem_irrefl M _ (e ▸ w.1),w.2⟩
    · rintro ⟨a,i,hi,rfl⟩
      exact ⟨p.ord hi a,_,hi,rfl⟩
  refine ⟨t,y,p,g,?_,r⟩
  intro a ha
  obtain ⟨ne,i,hi,rfl⟩ := (g _).mp ha
  have w : Slot M n (tagged M A B) u := h.1
  have z := (w.entry hi).1
  rw [r.fixed hi ne,mem_tagged] at z
  rcases z with ⟨q,_,eq⟩|⟨x,hx,eq⟩
  · exact (tags_ne M _ _ eq.symm).elim
  · exact (op_inj (M:=M) eq).2.symm ▸ hx

theorem pattern_unique {v : M.obj} (hκ : M.Ordinal κ)
    (p : Pattern n κ t) (q : Pattern n κ v) (a : Fills n κ t u) (b : Fills n κ v u) :
    t = v := by
  have e i hi := (a i hi).trans (b i hi).symm
  rcases slot_linear (ordinal_succ hκ) p.1 q.1 with r|⟨i,hi,w,_⟩|⟨i,hi,w,_⟩
  · exact r
  · rw [e i hi] at w; exact (mem_irrefl M _ w).elim
  · rw [e i hi] at w; exact (mem_irrefl M _ w).elim

theorem Pattern.tags (h : Pattern n κ t) : ∃ y, Tags n κ t y := by
  obtain ⟨y,hy⟩ := sep (M:=M) κ (p:=fun α => ∃ i, M.mem i n.v ∧ read M t i = α) (by fo)
  refine ⟨y,fun α => (hy α).trans ?_⟩
  constructor
  · exact fun w => ⟨fun e => mem_irrefl M _ (e ▸ w.1),w.2⟩
  · rintro ⟨a,i,hi,rfl⟩
    exact ⟨h.ord hi a,_,hi,rfl⟩

def Low (n : N M) (κ Y : M.obj) :=
  Y ≠ M.empty ∧ ∃ t, Pattern n κ t ∧ Tags n κ t Y ∧ ThreeHoles n κ t

def High (n : N M) (κ t : M.obj) :=
  Pattern n κ t ∧ ¬ ThreeHoles n κ t

def LowDom (n : N M) (κ p : M.obj) :=
  ∃ r Y, M.mem r (cantor M) ∧ Low n κ Y ∧ p = M.ordered r Y

def Roster (n : N M) (κ f g : M.obj) :=
  graph M.mem f (LowDom n κ) (fun x => M.mem x κ) ∧
  graph M.mem g (High n κ) (fun x => M.mem x κ)

def Covers (n : N M) (κ f g : M.obj) :=
  ∀ B, full M.mem B κ → ∀ α, M.mem α κ →
    (∃ r Y, M.mem r (cantor M) ∧ Low n κ Y ∧ sub M.mem Y B ∧
      app M.mem f (M.ordered r Y) α) ∨
    (∃ t Y, High n κ t ∧ Tags n κ t Y ∧ sub M.mem Y B ∧ app M.mem g t α)

theorem inj_set (M : Model.{u}) (n : N M) (X : M.obj) :
    ∃ S, ∀ u, M.mem u S ↔ InjTuple M n X u := by
  obtain ⟨I,hI⟩ := slot_set M n X
  obtain ⟨S,hS⟩ := sep I (M:=M) (p:=fun u => ∀ i j, M.mem i n.v → M.mem j n.v →
    read M u i = read M u j → i = j) (by fo)
  exact ⟨S,fun u => by rw [hS,hI]; rfl⟩

theorem high_set (n : N M) (κ : M.obj) : ∃ S, ∀ t, M.mem t S ↔ High n κ t := by
  obtain ⟨I,hI⟩ := slot_set M n (M.succ κ)
  obtain ⟨S,hS⟩ := sep I (M:=M) (p:=High n κ)
    (by unfold High Pattern Slot graph ExistsUnique ThreeHoles Hole
        simp only [app_iff,op_iff]
        fo)
  exact ⟨S,fun t => (hS t).trans ⟨And.right,fun h => ⟨(hI _).mpr h.1.1,h⟩⟩⟩

theorem low_set (n : N M) (κ : M.obj) : ∃ S, ∀ p, M.mem p S ↔ LowDom n κ p := by
  let B := M.sUnion (M.pair (cantor M) (M.power κ))
  obtain ⟨S,hS⟩ := sep (M.power (M.power B)) (M:=M) (p:=LowDom n κ)
    (by unfold LowDom Low Pattern Slot graph ExistsUnique Tags ThreeHoles Hole
        simp only [app_iff,op_iff]
        fo)
  refine ⟨S,fun p => (hS p).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨r,Y,hr,⟨_,t,f,g,_⟩,rfl⟩ := h
  have rB : M.mem r B := (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),hr⟩
  have yB : M.mem Y B := (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),
    (M.power_spec _ _).mpr (g.subset f)⟩
  apply (M.power_spec _ _).mpr
  intro p hp
  rcases (M.pair_spec _ _ _).mp hp with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro x hx <;>
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;> assumption

end InvariantsUniversality.Chapter6.InternalJ
