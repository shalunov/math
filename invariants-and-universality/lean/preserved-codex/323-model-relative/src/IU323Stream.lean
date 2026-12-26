import IU323Base
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

theorem noStream (h : FiniteIn M a) (t : M.obj)
    (into : ∀ i : N M, M.mem (read M t i.v) a)
    (inj : ∀ i j : N M, read M t i.v = read M t j.v → i = j) : False := by
  obtain ⟨n,s,hs⟩ := h
  have step : ∀ n : N M, ∃ k : N M, ∀ i j : N M, i < n →
      read M t j.v = read M s i.v → j < k := by
    apply D.ind
    · fo
    · exact ⟨0,fun i _ hi => (lt0 i hi).elim⟩
    · rintro m ⟨k,hk⟩
      have u : ∃ l : N M, ∀ j : N M, read M t j.v = read M s m.v → j < l := by
        by_cases e : ∃ j : N M, read M t j.v = read M s m.v
        · obtain ⟨i,hi⟩ := e
          exact ⟨S i,fun j hj => (inj j i (hj.trans hi.symm)).symm ▸ next i⟩
        · exact ⟨0,fun j hj => (e ⟨j,hj⟩).elim⟩
      obtain ⟨l,hl⟩ := u
      refine ⟨plus k l,fun i j hij hj => ?_⟩
      rcases ltS.mp hij with rfl|hij
      · exact tll (hl j hj) (leQ _ _)
      · exact tll (hk _ _ hij hj) (leP _ _)
  obtain ⟨k,hk⟩ := step n
  obtain ⟨i,hi,e⟩ := hs _ (into k)
  exact ir k (hk _ _ hi e.symm)

theorem infiniteOf {F : M.obj → M.obj} (d : V (base M) F)
    (into : ∀ i : N M, M.mem (F i.v) a)
    (inj : ∀ i j : N M, F i.v = F j.v → i = j) : ¬ FiniteIn M a := by
  obtain ⟨t,h⟩ := graph M.omega d
  exact fun u => noStream u t (fun i => by rw [h.rd i.ok]; exact into i)
    (fun i j e => inj i j (by rwa [h.rd i.ok,h.rd j.ok] at e))

def First (M : Model.{u}) (s a : M.obj) (i : N M) :=
  M.mem (read M s i.v) a ∧ ∀ j : N M, j < i → read M s j.v ≠ read M s i.v

theorem least {p : N M → Prop} (d : D (base M) (fun x => p (asN M x)))
    (e : ∃ i, p i) : ∃ i, p i ∧ ∀ j, j < i → ¬ p j := by
  obtain ⟨a,ha⟩ := sep M.omega d
  have h (i : N M) : M.mem i.v a ↔ p i := by rw [ha,asN_v,and_iff_right i.ok]
  have ne : a ≠ M.empty := by
    obtain ⟨i,hi⟩ := e
    exact fun w => M.empty_spec i.v (w ▸ (h i).mpr hi)
  obtain ⟨z,hz,u⟩ := M.foundation a ne
  let i : N M := ⟨z,((ha z).mp hz).1⟩
  exact ⟨i,(h i).mp hz,fun j hj k => u j.v hj ((h j).mpr k)⟩

def jump (M : Model.{u}) (s a : M.obj) (k : N M) :=
  pick (0 : N M) fun i => (k ≤ i ∧ First M s a i) ∧
    ∀ j, j < i → ¬ (k ≤ j ∧ First M s a j)

theorem vjump (s a : M.obj) {k : Γ → N M} (h : Num A k) :
    Num A (fun x => jump M s a (k x)) := by
  unfold jump First
  apply Num.pick
  fo

theorem stream (u : Count M a) (v : ¬ FiniteIn M a) :
    ∃ t, (∀ i : N M, M.mem (read M t i.v) a) ∧
      ∀ i j : N M, read M t i.v = read M t j.v → i = j := by
  obtain ⟨s,hs⟩ := u
  have jp (k : N M) : k ≤ jump M s a k ∧ First M s a (jump M s a k) := by
    have e : ∃ i, k ≤ i ∧ First M s a i := by
      apply byContradiction
      intro hn
      apply v
      refine ⟨k,s,fun x hx => ?_⟩
      obtain ⟨i,hi,mi⟩ := least (p:=fun i : N M => read M s i.v = x) (by fo) (hs _ hx)
      rcases total k i with h|h
      · subst x; exact (hn ⟨i,h,hx,mi⟩).elim
      · exact ⟨i,h,hi⟩
    obtain ⟨i,hi⟩ := least (p:=fun i => k ≤ i ∧ First M s a i) (by unfold First; fo) e
    have w (z : N M) (hz : (k ≤ z ∧ First M s a z) ∧
        ∀ j, j < z → ¬ (k ≤ j ∧ First M s a j)) : z = i := by
      rcases total i z with (e|e)|e
      · exact e.symm
      · exact (hz.2 i e hi.1).elim
      · exact (hi.2 z e hz.1).elim
    rw [jump,pick_spec (p:=fun z => (k ≤ z ∧ First M s a z) ∧ ∀ j, j < z → ¬ (k ≤ j ∧ First M s a j)) hi w]
    exact hi.1
  let g := fun (_ j : N M) => jump M s a (S j)
  let l := iter (jump M s a 0) g
  have ds : Step g := fun _ hj => vjump _ _ hj.s
  have dl {Δ : Type u} {B : Ctx M Δ} {i : Δ → N M} (h : Num B i) :
      Num B (fun x => l (i x)) :=
    Num.iter (s:=fun _ => g) (Num.const _) h (ds (Num.norm (V.last _).up) (Num.norm (V.last _)))
  have succ (i : N M) : l (S i) = jump M s a (S (l i)) := iter_succ _ ds i
  have first (i : N M) : First M s a (l i) := by
    rcases casesN i with rfl|⟨j,rfl⟩
    · unfold l; rw [iter_zero _ ds]; exact (jp _).2
    · rw [succ]; exact (jp _).2
  have strict : ∀ j : N M, ∀ i, i < j → l i < l j := by
    apply D.ind
    · apply D.allN; apply D.imp
      · fo
      · apply Num.lt <;> apply dl <;> fo
    · exact fun i h => (lt0 i h).elim
    · intro j ih i hij
      have w : l j < l (S j) := by rw [succ]; exact Sle.mp (jp _).1
      rcases ltS.mp hij with rfl|e
      · exact w
      · exact trans (ih _ e) w
  obtain ⟨t,ht⟩ := graph (F:=fun x => read M s (l (asN M x)).v) M.omega
    (by apply V.rd (V.const _); exact (dl (Num.norm (V.root M))).v)
  have eq (i : N M) : read M t i.v = read M s (l i).v := by rw [ht.rd i.ok,asN_v]
  refine ⟨t,fun i => ?_,fun i j e => ?_⟩
  · rw [eq]; exact (first i).1
  · rw [eq,eq] at e
    rcases total i j with (h|h)|h
    · exact h
    · exact ((first j).2 _ (strict _ _ h) e).elim
    · exact ((first i).2 _ (strict _ _ h) e.symm).elim

end IU323
