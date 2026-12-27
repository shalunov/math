import S223Inputs
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

variable {x y l p q : Real M}

/-- Internal law of one fair real, at the empty-set label. -/
def AE (M : Model.{u}) (P : Real M → Prop) :=
  Typical M (single M M.empty) (fun t => P (row M t M.empty))

theorem row_iff (i j : M.obj) (P : Real M → Prop) :
    Typical M (single M i) (fun t => P (row M t i)) ↔
    Typical M (single M j) (fun t => P (row M t j)) := by
  suffices h : ∀ i j, Typical M (single M i) (fun t => P (row M t i)) →
      Typical M (single M j) (fun t => P (row M t j)) from ⟨h i j,h j i⟩
  intro a b h
  have v : Into M (single M a) (single M b) (fun _ => b) :=
    ⟨V.const _,fun _ _ => single_mem.mpr rfl,fun _ _ u w _ =>
      (single_mem.mp u).trans (single_mem.mp w).symm⟩
  apply (pull v h).imp
  intro t _ e
  rwa [sel_at v.1 t (single_mem.mpr rfl)] at e

theorem ae_at (i : M.obj) (P : Real M → Prop) :
    AE M P ↔ Typical M (single M i) (fun t => P (row M t i)) :=
  row_iff M.empty i P

theorem AE.imp {P Q : Real M → Prop} (h : AE M P) (g : ∀ u, P u → Q u) : AE M Q :=
  Typical.imp h (fun _ _ => g _)

theorem AE.both {P Q : Real M → Prop} (h : AE M P) (g : AE M Q) :
    AE M (fun x => P x ∧ Q x) := typical_pair h g

theorem AE.choose {P : Real M → Prop} (h : AE M P) : ∃ x, P x := by
  obtain ⟨t,_,e⟩ := witness (finite_countable (single_fin _ _)) h
  exact ⟨_,e⟩

theorem ae_all {P : Real M → Prop} (g : ∀ u, P u) : AE M P :=
  typical_all (fun _ _ => g _)

theorem jcong (h : degree x = degree y) (v : degree p = degree q) :
    degree (join x p) = degree (join y q) := by
  obtain ⟨a,b⟩ := (degree_eq _ _).mp h
  obtain ⟨c,d⟩ := (degree_eq _ _).mp v
  exact (degree_eq _ _).mpr
    ⟨join_le (a.trans (join_l _ _)) (c.trans (join_r _ _)),
      join_le (b.trans (join_l _ _)) (d.trans (join_r _ _))⟩

def out (H : M.obj) (x y : Real M) := read M H (degree (join x y))

def InCore (H : M.obj) (x : Real M) (d : M.obj) :=
  AE M (fun y => M.mem d (out H x y))

def core (H : M.obj) (x : Real M) :=
  pick M.empty (fun C => ∀ d, M.mem d C ↔ M.mem d (degreeSpace M) ∧ InCore H x d)

theorem d_core {h : Γ → M.obj} {b : Γ → Real M} (g : V A h) (p : RV A b) :
    V A (fun a => core (h a) (b a)) := by
  apply V.pick (r:= fun a C => ∀ d, M.mem d C ↔
    M.mem d (degreeSpace M) ∧ InCore (h a) (b a) d) (V.const _)
  unfold InCore AE out row
  cp223
  exact p.up.up.up

theorem mem_core (h : unary M H) (x : Real M) (d : M.obj) :
    M.mem d (core H x) ↔ InCore H x d := by
  obtain ⟨c,e⟩ := sep (degreeSpace M) (p:=InCore H x)
    (by unfold InCore AE out row; cp223)
  rw [core,pick_spec e (fun _ v => M.ext _ _ fun z => (v z).trans (e z).symm),e]
  refine and_iff_right_of_imp fun u => ?_
  obtain ⟨y,v⟩ := AE.choose u
  obtain ⟨w,rfl⟩ := (h (join x y)).2 _ v
  exact degree_bound w

theorem core_pos (ad : AD M) (h : unary M H) (x : Real M) (i d : M.obj) :
    M.mem d (core H x) ↔ Positive M (single M i) (fun t => M.mem d (out H x (row M t i))) := by
  rw [mem_core h,InCore,ae_at i]
  have c := finite_countable (single_fin M i)
  refine ⟨tpPos c,fun pos => ?_⟩
  apply (zero_one_of_ad M ad c _ (by unfold out row; cp223) ?_).resolve_right pos
  intro r t _ _ k
  unfold out
  rw [jcong (x:=x) rfl (tail_degree (k i (single_mem.mpr rfl)))]

theorem core_data (ad : AD M) (h : unary M H) (x : Real M) :
    FiniteIn M (core H x) ∧ DegreeSet M (core H x) ∧
    AE M (fun y => M.sub (core H x) (out H x y)) := by
  obtain ⟨f,v⟩ := finite_conditional (fair_facts_of_ad M ad)
    (finite_countable (single_fin M M.empty)) (C:=core H x)
    (fun t => out H x (row M t M.empty)) (by unfold out row; cp223)
    (fun t => (h _).1) (fun _ _ _ _ k => by
      unfold out; rw [jcong (x:=x) rfl (tail_degree (k M.empty (single_mem.mpr rfl)))])
    (fun d hd => (mem_core h x d).mp hd)
  refine ⟨f,?_,v⟩
  obtain ⟨t,_,s⟩ := witness (finite_countable (single_fin _ _)) v
  exact fun d hd => (h _).2 _ (s _ hd)

theorem core_congr (h : unary M H) (v : degree x = degree y) : core H x = core H y := by
  apply M.ext
  intro d
  rw [mem_core h,mem_core h]
  unfold InCore out
  simp only [fun z => jcong (p:=z) v rfl]

end IU223FO.Slice
