import IU225Allocate
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {C : Ctx M Γ} {a b : Γ → M.obj} {i : Γ → N M}
theorem allReal {r : Γ → Real M → Prop}
    (d : D C.up (fun x => r x.1 (view M x.2))) : D C (fun x => ∀ n, r x n) :=
  (D.all (r:=fun a x => r a (view M x)) d).congr fun _ =>
    ⟨fun h n => by simpa only [view_eq] using h n.v,fun h _ => h _⟩

def get (a : M.obj) (i : N M) := read M a i.v
def Rows (A : ListCode M) (a : M.obj) :=
  ∀ i, A.Pos i → ∃ r : Real M, get a i = degree r
def Exact (A : ListCode M) (a : M.obj) :=
  ∀ t, M.mem t a ↔ ∃ i, A.Pos i ∧ t = M.ordered i.v (get a i)

theorem posD (A : ListCode M) (h : Num C i) : D C (fun t => A.Pos (i t)) := by
  unfold ListCode.Pos ListCode.len Has; fd
theorem getV (ha : V C a) (h : Num C i) : V C (fun t => get (a t) (i t)) :=
  ha.rd h.v

syntax "wstep" : tactic
macro_rules
 | `(tactic| wstep) => `(tactic| first
    | with_reducible apply allReal | with_reducible apply V.degree
    | with_reducible apply getV | with_reducible apply posD | fo5)
macro "wfo" : tactic => `(tactic| repeat' wstep)
theorem rowsD (A : ListCode M) (h : V C a) : D C (fun t => Rows A (a t)) := by
  unfold Rows; wfo
theorem exactD (A : ListCode M) (h : V C a) : D C (fun t => Exact A (a t)) := by
  unfold Exact; wfo

def Align (A : ListCode M) (a b : M.obj) :=
  ∃ g, Perm A g ∧ ∀ x, A.Pos x → get a x = get b (g x)

theorem alignD (A : ListCode M) (u : V C a) (v : V C b) :
    D C (fun t => Align A (a t) (b t)) := by
  let P := fun t => ∃ g : M.obj,
    (∀ i, A.Pos i → A.Pos (val M g i)) ∧
    (∀ i, A.Pos i → lo (val M g i) = lo i) ∧
    (∀ i j, A.Pos i → A.Pos j → val M g i = val M g j → i = j) ∧
    (∀ j, A.Pos j → ∃ i, A.Pos i ∧ val M g i = j) ∧
    (∀ x, A.Pos x → get (a t) x = get (b t) (val M g x))
  have d : D C P := by unfold P; wfo
  apply d.congr
  intro t
  constructor
  · rintro ⟨g,h,l,k,o,e⟩
    exact ⟨_,⟨graph_exists (by fd),h,l,k,o⟩,e⟩
  · rintro ⟨g,h,e⟩
    obtain ⟨r,rfl⟩ := h.coded.repr
    exact ⟨r,h.maps,h.same,h.inj,h.onto,e⟩

variable {A B : ListCode M} {r s t : M.obj}
theorem Align.refl (A : ListCode M) (r : M.obj) : Align A r r :=
  ⟨id,perm_id A,fun _ _ => rfl⟩
theorem Align.symm (h : Align A r s) : Align A s r := by
  obtain ⟨g,v,e⟩ := h
  obtain ⟨f,u,_,k⟩ := v.inverse
  refine ⟨_,u,fun i hi => ?_⟩
  exact (congrArg (get s) (k i hi).symm).trans (e _ (u.maps i hi)).symm
theorem Align.trans (h : Align A r s) (k : Align A s t) : Align A r t := by
  obtain ⟨g,v,e⟩ := h
  obtain ⟨f,u,d⟩ := k
  exact ⟨_,u.comp v,fun i hi => (e _ hi).trans (d _ (v.maps i hi))⟩
theorem Align.rows (h : Align A r s) (v : Rows A s) : Rows A r := by
  obtain ⟨g,u,e⟩ := h
  intro i hi; rw [e i hi]; exact v _ (u.maps _ hi)

theorem normalize (A : ListCode M) (r : M.obj) :
    ∃ b, Exact A b ∧ ∀ i, A.Pos i → get b i = get r i := by
  obtain ⟨S,h⟩ := sep (M:=M) M.omega (p:=fun x => A.Pos (asN M x)) (by wfo)
  obtain ⟨b,d⟩ := replace (M:=M) S (f:=fun x => M.ordered x (read M r x)) (by fd)
  have e (i) (hi : A.Pos i) : get b i = get r i := by
    apply pick_spec (p:=M.atPair b i.v)
    · exact (d _).mpr ⟨_,(h _).mpr ⟨i.ok,by rwa [asN_v]⟩,rfl⟩
    intro z hz
    obtain ⟨x,_,u⟩ := (d _).mp hz
    obtain ⟨rfl,l⟩ := op_inj (M:=M) u
    exact l
  refine ⟨b,fun z => ?_,e⟩
  rw [d]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨v,w⟩ := (h _).mp hx
    let i : N M := ⟨x,v⟩
    have a : A.Pos i := by simpa only [asN_v] using (show A.Pos (asN M i.v) from w)
    exact ⟨i,a,by rw [e _ a]; rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,(h i.v).mpr ⟨i.ok,by rwa [asN_v]⟩,by rw [e _ hi]; rfl⟩

def pairSpace (M : Model.{u}) (s t : M.obj) :=
  M.power (M.power (M.sUnion (M.pair s t)))
theorem pairMem {x y : M.obj} (u : M.mem x s) (v : M.mem y t) :
    M.mem (M.ordered x y) (pairSpace M s t) := by
  let b := M.sUnion (M.pair s t)
  have l : M.mem x b := (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),u⟩
  have k : M.mem y b := (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),v⟩
  apply (M.power_spec _ _).mpr
  intro z hz
  apply (M.power_spec _ _).mpr
  rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;>
    intro i hi <;> rcases (M.pair_spec _ _ _).mp hi with rfl|rfl <;> assumption

def arraySpace (M : Model.{u}) :=
  M.power (pairSpace M M.omega (M.power (M.power M.omega)))
theorem bounded (u : Exact A r) (v : Rows A r) : M.mem r (arraySpace M) := by
  apply (M.power_spec _ _).mpr
  intro t ht
  obtain ⟨i,h,rfl⟩ := (u t).mp ht
  apply pairMem i.ok
  obtain ⟨x,e⟩ := v i h
  rw [e]
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨y,rfl,_⟩ := (degree_spec x z).mp hz
  exact (M.power_spec _ _).mpr y.sub

def orbitOf (A : ListCode M) (r : M.obj) :=
  pick M.empty fun o => ∀ b, M.mem b o ↔
    M.mem b (arraySpace M) ∧ Exact A b ∧ Align A r b
theorem orbitV (A : ListCode M) (h : V C a) :
    V C (fun t => orbitOf A (a t)) := by
  unfold orbitOf
  apply V.pick (V.const _)
  repeat' first | with_reducible apply exactD | with_reducible apply alignD | wstep
theorem orbit_spec (A : ListCode M) (r b : M.obj) :
    M.mem b (orbitOf A r) ↔ M.mem b (arraySpace M) ∧ Exact A b ∧ Align A r b := by
  obtain ⟨o,h⟩ := sep (M:=M) (arraySpace M) (p:=fun b => Exact A b ∧ Align A r b)
    ((exactD A (V.root _)).and (alignD A (V.const r) (V.root _)))
  unfold orbitOf
  rw [pick_spec (p:=fun o => ∀ b, M.mem b o ↔ M.mem b (arraySpace M) ∧
    Exact A b ∧ Align A r b) h (fun z hz => M.ext z o fun x => (hz x).trans (h x).symm)]
  exact h b
theorem orbitMem (A : ListCode M) (r : M.obj) :
    M.mem (orbitOf A r) (M.power (arraySpace M)) :=
  (M.power_spec _ _).mpr fun _ hb => ((orbit_spec _ _ _).mp hb).1

theorem Align.eq (h : Align A r s) : orbitOf A r = orbitOf A s := by
  apply M.ext; intro b; rw [orbit_spec,orbit_spec]
  exact ⟨fun ⟨v,u,d⟩ => ⟨v,u,h.symm.trans d⟩,fun ⟨v,u,d⟩ => ⟨v,u,h.trans d⟩⟩
theorem align_of_eq (h : Rows A r) (e : orbitOf A r = orbitOf A s) : Align A r s := by
  obtain ⟨b,u,w⟩ := normalize A r
  have a : Align A r b := ⟨_,perm_id A,fun i hi => (w i hi).symm⟩
  have m := (orbit_spec A r b).mpr ⟨bounded u (a.symm.rows h),u,a⟩
  rw [e] at m
  exact a.trans ((orbit_spec _ _ _).mp m).2.2.symm
end IU225
