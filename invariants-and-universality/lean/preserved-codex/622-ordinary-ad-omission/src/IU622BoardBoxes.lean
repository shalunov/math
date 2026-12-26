import IU622IndexBoards
open IU16410 IU823FO Classical IU622F
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU622Join
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

open IU311Internal

/-- A board coordinate is a subset of the model's omega. -/
def dot (M : Model.{u}) (p : M.obj) (i k : N M) : N M :=
  if M.mem k.v (read M p i.v) then 1 else 0

theorem numDot (hf : V A f) (hi : Num A i) (hk : Num A k) :
    Num A (fun s => dot M (f s) (i s) (k s)) := by
  unfold dot; fd

theorem dot_iff (p q : M.obj) (i k : N M) :
    dot M p i k = dot M q i k ↔
      (M.mem k.v (read M p i.v) ↔ M.mem k.v (read M q i.v)) := by
  unfold dot
  by_cases a : M.mem k.v (read M p i.v) <;> by_cases b : M.mem k.v (read M q i.v) <;>
    simp [a,b,nz,Ne.symm nz]

theorem dot_bool (p : M.obj) (i k : N M) : bool (dot M p i k) = dot M p i k := by
  unfold dot; split <;> simp

def Box (M : Model.{u}) (n : N M) (p : M.obj) (w : N M) :=
  ∀ i, i < n → ∀ k, k < lo (look w i) → dot M p i k = bool (look (look w i) k)

theorem boxD (hn : Num A i) (hf : V A f) (hw : Num A j) :
    D A (fun s => Box M (i s) (f s) (j s)) := by
  unfold Box dot; fw

theorem bound_width (n w : N M) : ∃ k, ∀ i, i < n → lo (look w i) ≤ k :=
  uniform (P:=fun i k => lo (look w i) ≤ k) (by fw)
    (fun _ _ _ e v => ll v e) n (fun _ _ => ⟨_,refl _⟩)

theorem small_slots (n : N M) : IU311Internal.Small M n.v := by
  obtain ⟨u,on,e⟩ := map_exists n.v (f:=id) (V.root M)
  exact ⟨n,u,on,fun i j hi hj v => (e i hi).symm.trans (v.trans (e j hj)),
    fun i hi => (e i hi).symm ▸ hi⟩

theorem slot {n : N M} {x : M.obj} (h : M.mem x n.v) :
    ∃ i : N M, i.v = x ∧ i < n :=
  ⟨⟨x,IU622.nat_sub (zf M) _ n.ok x h⟩,rfl,h⟩

theorem box_open {n w : N M} {p : M.obj} (b : Box M n p w) :
    ∃ k : N M, ∀ q, cylinder M n.v k p q → Box M n q w := by
  obtain ⟨k,bound⟩ := bound_width n w
  refine ⟨k,?_⟩
  intro q h i hi l hl
  exact ((dot_iff p q i l).mpr (h i.v hi l (tll hl (bound i hi)))).symm.trans (b i hi l hl)

theorem realize (n w : N M) : ∃ p, IU311Internal.Fits M n.v M.empty p ∧ Box M n p w := by
  let a := fun x => tape (fun k => look (look w (asN M x)) k)
  have v : V (base M) (fun x => (a x).v) := by
    apply RV.v
    apply FnV.tape
    unfold FnV; fw
  obtain ⟨p,on,e⟩ := map_exists n.v v
  refine ⟨p,⟨⟨on,?_⟩,empty_sub _⟩,?_⟩
  · intro x hx
    rw [e _ hx]
    exact (real_iff _ _).mpr ⟨a x,rfl⟩
  · intro i hi k _
    unfold dot
    rw [e i.v hi]
    change bit (a i.v) k = _
    unfold a
    rw [asN_v]
    exact Inside.bit_tape (a:=fun l => look (look w i) l) (graph_exists (by fw)) k

/-- Retain each raw entry of v even if it is not a canonical bit. -/
def extendWord (p : M.obj) (v i k : N M) :=
  IU823FO.tab (plus k (lo (look v i))) (fun l =>
    if l < lo (look v i) then look (look v i) l else dot M p i l)

def thicken (p : M.obj) (n v k : N M) :=
  IU823FO.tab n (fun i => extendWord p v i k)

theorem thick_entry (p : M.obj) {n i : N M} (v k : N M) (hi : i < n) :
    lo (look (thicken p n v k) i) = plus k (lo (look v i)) ∧
    ∀ j, j < plus k (lo (look v i)) → look (look (thicken p n v k) i) j =
      if j < lo (look v i) then look (look v i) j else dot M p i j := by
  have h : Inside (fun i => extendWord p v i k) := graph_exists (by
    unfold extendWord dot
    apply Num.tab
    · fw
    unfold FnV; fw)
  have g : Inside (fun j => if j < lo (look v i) then look (look v i) j else dot M p i j) :=
    graph_exists (by unfold dot; fw)
  unfold thicken
  rw [look_tab h hi,extendWord,lo_tab]
  exact ⟨rfl,fun _ e => look_tab g e⟩

theorem thick_pre (p : M.obj) (n v k : N M) :
    ∀ i, i < n → Pre (look v i) (look (thicken p n v k) i) := by
  intro i hi
  obtain ⟨e,a⟩ := thick_entry p v k hi
  refine ⟨by rw [e]; exact leQ _ _,?_⟩
  intro j hj
  rw [a _ (tll hj (leQ _ _)),ite_eq_left hj]

theorem thick_cyl {p q : M.obj} {n v k : N M} (e : Box M n p v)
    (b : Box M n q (thicken p n v k)) : cylinder M n.v k p q := by
  intro x hx j hj
  obtain ⟨i,rfl,hi⟩ := slot hx
  obtain ⟨u,a⟩ := thick_entry p v k hi
  have z := tll hj (leP k (lo (look v i)))
  have t := b i hi j (by rw [u]; exact z)
  apply (dot_iff _ _ _ _).mp
  rw [t,a _ z]
  by_cases c : j < lo (look v i)
  · rw [ite_eq_left c]; exact e i hi j c
  · rw [ite_eq_right c,dot_bool]

end IU622Join
