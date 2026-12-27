import RN223Law
open IU16410 IU823FO.Machine IU222FO
open IU823FO hiding row
noncomputable section
namespace IU223FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U : M.obj}

def Emb (M : Model.{u}) (I p : M.obj) :=
  (∀ i, M.mem i I → M.mem (read M p i) M.omega) ∧
  ∀ i j, M.mem i I → M.mem j I → read M p i = read M p j → i = j

def sel (M : Model.{u}) (I t : M.obj) (f : M.obj → M.obj) :=
  rowsOf M I (fun i => row M t (f i))

theorem sel_at {f : M.obj → M.obj} (d : V (base M) f)
    (t : M.obj) (h : M.mem i I) : row M (sel M I t f) i = row M t (f i) :=
  row_rowsOf (f:=fun i => row M t (f i)) (by unfold row; fu) h

theorem sel_rows {f : M.obj → M.obj} (d : V (base M) f)
    (t : M.obj) : Rows M I (sel M I t f) :=
  rows_rowsOf (f:=fun i => row M t (f i)) (by unfold row; fu)

theorem d_sel {l t : Γ → M.obj} {f : Γ → M.obj → M.obj}
    (u : V A l) (v : V A t) (w : V A.up (fun x => f x.1 x.2)) :
    V A (fun x => sel M (l x) (t x) (f x)) := by
  apply V.pick (r:=fun x => ArrayOf M (l x) (fun i => (row M (t x) (f x i)).v)) (V.const _)
  unfold ArrayOf row
  have v' : V A.up.up.up (fun x => f x.1.1.1 x.2) := by
    apply V.pull (B:=A.up.up.up) (r:=fun x => (x.1.1.1,x.2)) w
    intro b hb
    rcases hb with rfl|⟨g,h,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,.inr ⟨_,.inr ⟨_,h,rfl⟩,rfl⟩,rfl⟩
  fu
  exact v'

def Into (M : Model.{u}) (I J : M.obj) (f : M.obj → M.obj) :=
  V (base M) f ∧ (∀ i, M.mem i I → M.mem (f i) J) ∧
  ∀ i j, M.mem i I → M.mem j I → f i = f j → i = j

theorem pull {f : M.obj → M.obj} (u : Into M I J f) {P : M.obj → Prop}
    (h : Typical M I P) : Typical M J (fun t => P (sel M I t f)) :=
  transport_null h f _ (fun r _ => sel_rows u.1 r) (array M I f)
    (fun _ hi => array_read (array_spec u.1) hi) u.2.1 u.2.2 (fun t _ hi => sel_at u.1 t hi)

theorem sel_congr {f : M.obj → M.obj} (d : V (base M) f) {v w : M.obj}
    (q : ∀ i, M.mem i I → row M v (f i) = row M w (f i)) : sel M I v f = sel M I w f := by
  apply rows_eq (sel_rows d _) (sel_rows d _)
  intro j hj
  rw [sel_at d _ hj,sel_at d _ hj,q _ hj]

/-- Pullback in both directions, even for internal injections with unused
rows. No assumption of product uniqueness or zero-one enters here. -/
theorem pull_iff (sec : Sections M) (c : CountableIn M J)
    {f : M.obj → M.obj} (u : Into M I J f) {P : M.obj → Prop}
    (d : D (base M) (fun t => P (sel M I t f))) :
    Typical M J (fun t => P (sel M I t f)) ↔ Typical M I P := by
  refine ⟨fun h => ?_,pull u⟩
  obtain ⟨K,e⟩ := replace I u.1
  have sub : M.sub K J := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (e _).mp hz
    exact u.2.1 _ hi
  have mem (i) (hi : M.mem i I) : M.mem (f i) K := (e _).mpr ⟨i,hi,rfl⟩
  have s := (section_iff sec c sub (diff_spec _ _ _)
    (P:=fun t => P (sel M I t f)) d).mp h
  have b : Typical M K (fun t => P (sel M I t f)) := by
    apply s.imp
    intro t _ ht
    obtain ⟨w,_,hw⟩ := witness (tail_count c _) ht
    have eq : sel M I (splice M J K t w) f = sel M I t f :=
      sel_congr u.1 (fun i hi => by rw [splice_at (u.2.1 _ hi),ite_eq_left (mem _ hi)])
    rwa [eq] at hw
  let g := fun z => pick M.empty (fun i => M.mem i I ∧ read M (array M I f) i = z)
  have vg : V (base M) g := by
    apply V.pick (r:=fun z i => M.mem i I ∧ read M (array M I f) i = z) (V.const _)
    fo
  have inv (i) (hi : M.mem i I) : g (f i) = i := by
    apply pick_spec (p:=fun j => M.mem j I ∧ read M (array M I f) j = f i)
      ⟨hi,array_read (array_spec u.1) hi⟩
    rintro j ⟨hj,z⟩
    rw [array_read (array_spec u.1) hj] at z
    exact u.2.2 _ _ hj hi z
  have l : Into M K I g := by
    refine ⟨vg,?_,?_⟩
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := (e _).mp hz
      rwa [inv _ hi]
    intro z y hz hy a
    obtain ⟨i,hi,rfl⟩ := (e _).mp hz
    obtain ⟨j,hj,rfl⟩ := (e _).mp hy
    rw [inv i hi,inv j hj] at a
    rw [a]
  apply (pull l b).imp
  intro t ht m
  have eq : sel M I (sel M K t g) f = t := by
    apply rows_eq (sel_rows u.1 _) ht
    intro i hi
    rw [sel_at u.1 _ hi,sel_at vg _ (mem i hi),inv _ hi]
  rwa [eq] at m

def slot (M : Model.{u}) (p i : M.obj) := asN M (read M p i)

theorem slot_inj {p : M.obj} (u : Emb M I p) (hi : M.mem i I) (hj : M.mem j I)
    (e : slot M p i = slot M p j) : i=j :=
  u.2 i j hi hj (by simpa only [slot,asN,u.1 i hi,u.1 j hj,dite_eq_left] using congrArg N.v e)

def addr (M : Model.{u}) (p : M.obj) (n : N M) (i : M.obj) := (cp n (slot M p i)).v

def copy (M : Model.{u}) (I p : M.obj) (n : N M) (t : M.obj) :=
  sel M I t (addr M p n)

theorem vaddr (M : Model.{u}) (p : M.obj) (n : N M) : V (base M) (addr M p n) := by
  apply Num.v
  unfold slot
  fu

theorem into_copy {p : M.obj} (u : Emb M I p) (n : N M) :
    Into M I M.omega (addr M p n) :=
  ⟨vaddr _ _ _,fun _ _ => N.ok _,fun _ _ hi hj e =>
    slot_inj u hi hj (cp_inj (N.ext e)).2⟩

theorem d_copy {i p t : Γ → M.obj} {n : Γ → N M}
    (h : V A i) (u : V A p) (w : Num A n) (v : V A t) :
    V A (fun z => copy M (i z) (p z) (n z) (t z)) := by
  apply d_sel (f:=fun z => addr M (p z) (n z)) h v
  apply Num.v
  unfold slot
  fu

syntax "cp223step" : tactic
macro_rules
 | `(tactic| cp223step) => `(tactic| first
   | with_reducible apply d_copy | with_reducible apply d_lower
   | with_reducible apply d_vector | rnf1)
macro "cp223" : tactic => `(tactic| repeat' cp223step)

end IU223FO
