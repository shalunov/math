import IU823Join
open IU16410 IU823FO
noncomputable section
namespace IU225
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

def Has (s : M.obj) (i : N M) := M.mem i.v s
def collect (M : Model.{u}) (P : N M → Prop) :=
  pick M.empty fun s => ∀ x, M.mem x s ↔ M.mem x M.omega ∧ P (asN M x)

theorem collect_spec {P : N M → Prop} (d : D (base M) fun x => P (asN M x))
    (i : N M) : Has (collect M P) i ↔ P i := by
  obtain ⟨b,h⟩ := sep M.omega d
  unfold Has collect
  rw [pick_spec (p:=fun s => ∀ x, M.mem x s ↔ M.mem x M.omega ∧ P (asN M x)) h
    (fun z hz => M.ext z b fun x => (hz x).trans (h x).symm),h,asN_v,and_iff_right i.ok]

theorem code {f : Fn M} (d : Num (base M) fun x => f (asN M x)) :
    ∃ r, val M r = f := (graph_exists d).repr.imp fun _ h => h.symm

theorem minimum {s : M.obj} {a : N M} (ha : Has s a) :
    ∃ x : N M, Has s x ∧ ∀ y : N M, Has s y → x ≤ y := by
  have h (n : N M) : (∃ i : N M, i < n ∧ Has s i) →
      ∃ x : N M, Has s x ∧ ∀ y : N M, Has s y → x ≤ y := by
    apply D.ind (r:=fun n => (∃ i : N M, i < n ∧ Has s i) →
      ∃ x : N M, Has s x ∧ ∀ y : N M, Has s y → x ≤ y) _ _ _ n
    · unfold Has; fd
    · exact fun ⟨i,e,_⟩ => (lt0 i e).elim
    rintro n ih ⟨i,h,k⟩
    by_cases e : ∃ j : N M, j < n ∧ Has s j
    · exact ih e
    exact ⟨i,k,fun j hj => ll (ltS.mp h) ((total n j).resolve_right fun u => e ⟨j,u,hj⟩)⟩
  exact h (S a) ⟨a,IU823FO.next a,ha⟩

def flipAt (a b x : N M) := if x = a then b else if x = b then a else x
@[simp] theorem flip_l (a b : N M) : flipAt a b a = b := by simp [flipAt]
@[simp] theorem flip_r (a b : N M) : flipAt a b b = a := by
  by_cases h : b = a <;> simp [flipAt,h]
@[simp] theorem flip_twice (a b x : N M) : flipAt a b (flipAt a b x) = x := by
  by_cases h : x = a
  · subst x; simp
  by_cases k : x = b
  · subst x; simp
  simp [flipAt,h,k]
theorem flip_closed {P : N M → Prop} {a b x : N M} (ha : P a) (hb : P b) (hx : P x) :
    P (flipAt a b x) := by unfold flipAt; split; exact hb; split <;> assumption

/-- Internal cardinal equality of a subset of omega and a von Neumann natural.
The entire enumeration is read from a single model object. -/
def Lists (s : M.obj) (n : N M) (e : M.obj) :=
  (∀ i : N M, i < n → Has s (val M e i)) ∧
  (∀ i j : N M, i < n → j < n → val M e i = val M e j → i = j) ∧
  (∀ x : N M, Has s x → ∃ i : N M, i < n ∧ val M e i = x)
def Count (s : M.obj) (n : N M) := ∃ e, Lists s n e
def Sorted (s : M.obj) (n : N M) (e : M.obj) :=
  Lists s n e ∧ ∀ i j : N M, i < j → j < n → val M e i < val M e j

theorem sortExists (n : N M) (s : M.obj) (h : Count s n) : ∃ e, Sorted s n e := by
  apply D.ind (r:=fun n => ∀ s : M.obj, Count s n → ∃ e, Sorted s n e) _ _ _ n s h
  · unfold Sorted Count Lists Has; fd
  · rintro s ⟨e,t⟩; exact ⟨e,t,fun _ j _ hj => (lt0 j hj).elim⟩
  rintro n ih s ⟨e,t⟩
  have z : (0 : N M) < S n := ltS.mpr (zle _)
  obtain ⟨a,ha,le⟩ := minimum (t.1 0 z)
  obtain ⟨k,hk,ek⟩ := t.2.2 a ha
  let b := collect M fun i => Has s i ∧ i ≠ a
  have hb (i : N M) : Has b i ↔ Has s i ∧ i ≠ a :=
    collect_spec (P:=fun i => Has s i ∧ i ≠ a) (by unfold Has; fd) _
  let f := fun i => flipAt 0 k (S i)
  have hf {i} (hi : i < n) : f i < S n := flip_closed (P:=fun i => i < S n) z hk (ss.mpr hi)
  obtain ⟨r,hr⟩ := code (f:=fun i => val M e (f i)) (by unfold f flipAt; fd)
  have rest : Lists b n r := by
    unfold Lists; rw [hr]
    refine ⟨fun i hi => (hb _).mpr ⟨t.1 _ (hf hi),?_⟩,?_,?_⟩
    · intro u
      have w := congrArg (flipAt 0 k) (t.2.1 _ _ (hf hi) hk (u.trans ek.symm))
      simp only [f,flip_twice,flip_r] at w
      exact sn _ w
    · intro i j hi hj w
      have d := congrArg (flipAt 0 k) (t.2.1 _ _ (hf hi) (hf hj) w)
      simp only [f,flip_twice] at d
      exact injS d
    · intro x hx
      obtain ⟨u,v⟩ := (hb _).mp hx
      obtain ⟨j,hj,rfl⟩ := t.2.2 x u
      have p := flip_closed (P:=fun i => i < S n) z hk hj
      rcases casesN (flipAt 0 k j) with r|⟨i,r⟩
      · have d := congrArg (flipAt 0 k) r
        simp only [flip_twice,flip_l] at d
        exact (v (d ▸ ek : val M e j = a)).elim
      · exact ⟨i,ss.mp (r ▸ p),by simp only [f,← r,flip_twice]⟩
  obtain ⟨v,tv,ord⟩ := ih b ⟨r,rest⟩
  obtain ⟨u,hu⟩ := code (f:=fun i => if i = 0 then a else val M v (pred i)) (by fd)
  have u0 : val M u 0 = a := by simp [hu]
  have us (i) : val M u (S i) = val M v i := by simp [hu,sn]
  have gt {i} (hi : i < n) : a < val M v i := by
    obtain ⟨l,d⟩ := (hb _).mp (tv.1 i hi)
    exact (le _ l).resolve_left (Ne.symm d)
  have inc (i j : N M) (ij : i < j) (hj : j < S n) : val M u i < val M u j := by
    rcases casesN j with rfl|⟨j,rfl⟩
    · exact (lt0 _ ij).elim
    rw [us]
    rcases casesN i with rfl|⟨i,rfl⟩
    · rw [u0]; exact gt (ss.mp hj)
    rw [us]; exact ord i j (ss.mp ij) (ss.mp hj)
  refine ⟨u,⟨?_,?_,?_⟩,inc⟩
  · intro i hi
    rcases casesN i with rfl|⟨i,rfl⟩
    · rwa [u0]
    rw [us]; exact ((hb _).mp (tv.1 i (ss.mp hi))).1
  · intro i j hi hj w
    rcases total i j with (rfl|l)|l
    · rfl
    · exact (ne_of_lt (inc i j l hj) w).elim
    · exact (ne_of_lt (inc j i l hi) w.symm).elim
  · intro x hx
    by_cases w : x = a
    · exact ⟨0,z,u0.trans w.symm⟩
    obtain ⟨i,hi,e'⟩ := tv.2.2 x ((hb _).mpr ⟨hx,w⟩)
    exact ⟨S i,ss.mpr hi,(us i).trans e'⟩

variable {s e f : M.obj} {n m : N M}

theorem sorted_same (he : Sorted s n e) (hf : Sorted s m f) :
    ∀ i : N M, i < n → i < m → val M e i = val M f i := by
  let bad := collect M fun i => i < n ∧ i < m ∧ val M e i ≠ val M f i
  have spec (i : N M) : Has bad i ↔ i < n ∧ i < m ∧ val M e i ≠ val M f i :=
    collect_spec (P:=fun i => i < n ∧ i < m ∧ val M e i ≠ val M f i) (by fd) i
  intro i hn hm
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,t,low⟩ := minimum ((spec i).mpr ⟨hn,hm,ne⟩)
  obtain ⟨kn,km,neq⟩ := (spec k).mp t
  obtain ⟨j,hj,h⟩ := hf.1.2.2 _ (he.1.1 _ kn)
  obtain ⟨l,hl,g⟩ := he.1.2.2 _ (hf.1.1 _ km)
  have jk : k < j := by
    rcases total k j with (rfl|u)|u
    · exact (neq h.symm).elim
    · exact u
    · exact (nlt (low j ((spec j).mpr ⟨trans u kn,hj,fun w =>
        ne_of_lt u (he.1.2.1 _ _ (trans u kn) kn (w.trans h))⟩)) u).elim
  have lk : k < l := by
    rcases total k l with (rfl|u)|u
    · exact (neq g).elim
    · exact u
    · exact (nlt (low l ((spec l).mpr ⟨hl,trans u km,fun w =>
        ne_of_lt u (hf.1.2.1 _ _ (trans u km) km (w.symm.trans g))⟩)) u).elim
  have p := hf.2 _ _ jk hj
  have q := he.2 _ _ lk hl
  rw [h] at p
  rw [g] at q
  exact ir _ (trans p q)

theorem sorted_le (he : Sorted s n e) (hf : Sorted s m f) : n ≤ m := by
  rcases total n m with h|h
  · exact h
  obtain ⟨i,u,v⟩ := hf.1.2.2 _ (he.1.1 _ h)
  exact (ne_of_lt u (he.1.2.1 i m (trans u h) h ((sorted_same he hf i (trans u h) u).trans v))).elim

theorem count_unique (h : Count s n) (k : Count s m) : n = m := by
  obtain ⟨e,u⟩ := sortExists n s h
  obtain ⟨f,v⟩ := sortExists m s k
  exact anti (sorted_le u v) (sorted_le v u)

def rank (s : M.obj) (n x : N M) :=
  pick 0 (fun i : N M => i < n ∧ ∃ e, Sorted s n e ∧ val M e i = x)

theorem rank_at (h : Sorted s n e) {i : N M} (hi : i < n) : rank s n (val M e i) = i := by
  unfold rank
  apply pick_spec
  · exact ⟨hi,e,h,rfl⟩
  rintro j ⟨hj,f,t,u⟩
  exact h.1.2.1 _ _ hj hi ((sorted_same h t _ hj hj).trans u)

theorem rank_lt (h : Count s n) {x : N M} (hx : Has s x) : rank s n x < n := by
  obtain ⟨e,t⟩ := sortExists n s h
  obtain ⟨i,u,rfl⟩ := t.1.2.2 _ hx
  rwa [rank_at t u]

theorem rank_inj (h : Count s n) {x y : N M} (hx : Has s x) (hy : Has s y)
    (a : rank s n x = rank s n y) : x = y := by
  obtain ⟨e,t⟩ := sortExists n s h
  obtain ⟨i,u,rfl⟩ := t.1.2.2 _ hx
  obtain ⟨j,v,rfl⟩ := t.1.2.2 _ hy
  rw [rank_at t u,rank_at t v] at a
  exact congrArg _ a

theorem rank_onto (h : Count s n) {i : N M} (hi : i < n) :
    ∃ x : N M, Has s x ∧ rank s n x = i := by
  obtain ⟨e,t⟩ := sortExists n s h
  exact ⟨_,t.1.1 i hi,rank_at t hi⟩

variable {Γ : Type u} {A : Ctx M Γ} {r : Γ → M.obj} {i j : Γ → N M}
theorem rank_def (hs : V A r) (hn : Num A i) (hx : Num A j) :
    Num A (fun x => rank (r x) (i x) (j x)) := by
  unfold rank
  apply Num.pick
  unfold Sorted Lists Has
  fd

end IU225
