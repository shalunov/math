import IU311InternalToSlices

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2150000
set_option maxRecDepth 7900

def laterPools (M : Model.{u}) (P : M.obj) :=
  tab M M.omega (fun j => read M P (S (asN M j)).v)
def firstPool (M : Model.{u}) (P : M.obj) := read M P (0 : N M).v

theorem laterPools_spec (P : M.obj) :
    On M M.omega (laterPools M P) ∧
    ∀ j : N M, read M (laterPools M P) j.v = read M P (S j).v := by
  have e := tab_spec M.omega ((V.const P).rd (Num.norm (V.root M)).s.v)
  exact ⟨e.1,fun j => by have f := e.2 _ j.ok; rwa [asN_v] at f⟩

theorem raw_tail {P K : M.obj} (raw : Raw M P K) :
    Raw M (laterPools M P) (firstPool M P) := by
  have h := laterPools_spec P
  refine ⟨h.1,raw.runs 0,fun j => h.2 j ▸ raw.runs (S j),?_,?_,?_⟩
  · intro i j x y hx hy e
    rw [h.2 i,h.2 j] at e
    exact injS (raw.apart (S i) (S j) x y hx hy e)
  · intro j x y hx hy e
    rw [h.2 j] at e
    exact sn j (raw.apart (S j) 0 x y hx hy e)
  · intro x hx n l
    obtain ⟨j,jl,near⟩ := raw.dense x hx n (S l)
    rcases casesN j with rfl|⟨j,rfl⟩
    · exact (lt0 _ (Sle.mp jl)).elim
    · refine ⟨j,ltS.mp (Sle.mp jl),?_⟩
      intro y hy
      rw [h.2 j]
      exact near y hy

theorem in_later_in_original {P x : M.obj} (h : InPool M (laterPools M P) x) : InPool M P x := by
  obtain ⟨j,y,hy,e⟩ := h
  rw [(laterPools_spec P).2] at e
  exact ⟨S j,y,hy,e⟩

theorem in_first_in_original {P x y : M.obj} (hy : M.mem y (Cantor M)) (e : read M (firstPool M P) y = x) :
    InPool M P x := ⟨0,y,hy,e⟩

theorem first_later_separate {P K r x : M.obj} (raw : Raw M P K)
    (rr : M.mem r (Cantor M)) (later : InPool M (laterPools M P) x) :
    x ≠ read M (firstPool M P) r := by
  obtain ⟨j,y,hy,e⟩ := later
  rw [(laterPools_spec P).2] at e
  exact fun h => sn j (raw.apart (S j) 0 y r hy rr (e.trans h))

def widerDomain (M : Model.{u}) (d : M.obj) := plusSet M (M.singleton M.empty) d

theorem empty_not_ordered (a b : M.obj) : M.empty ≠ M.ordered a b := by
  intro e
  exact M.empty_spec (M.pair a a) (e.symm ▸ (M.pair_spec _ _ _).mpr (.inl rfl))

theorem empty_not_pattern (q : N M) : ¬ M.mem M.empty (patternDomain M q) := by
  intro h
  obtain ⟨c,j,_,_,e⟩ := (streamSlots_exact _ _).mp h
  exact empty_not_ordered c j e

theorem extra_split {d : M.obj} (h : ¬ M.mem M.empty d) :
    Split M (widerDomain M d) (M.singleton M.empty) d :=
  ⟨plus_mem M (M.singleton M.empty) d,
    fun _i hi hd => h (((singleton_iff _ _).mp hi) ▸ hd)⟩

def widerNumber (M : Model.{u}) (d f : M.obj) :=
  tab M (widerDomain M d) fun i => if i = M.empty then (0 : N M).v else (S (asN M (read M f i))).v

theorem vWiderDomain {Γ : Type u} {A : Ctx M Γ} {d : Γ → M.obj} (hd : V A d) :
    V A (fun t => widerDomain M (d t)) := by
  unfold widerDomain plusSet
  obj311

theorem vWiderNumber {Γ : Type u} {A : Ctx M Γ} {d f : Γ → M.obj} (hd : V A d) (hf : V A f) :
    V A (fun t => widerNumber M (d t) (f t)) := by
  apply vTab (vWiderDomain hd)
  exact V.ite ((V.last A).eq (V.const _)) (V.const _) (Num.norm (hf.up.rd (V.last A))).s.v

theorem widerNumber_spec {d f : M.obj} (no : ¬ M.mem M.empty d)
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    Injects M (widerDomain M d) (widerNumber M d f) ∧
    ∀ i, M.mem i (widerDomain M d) → M.mem (read M (widerNumber M d f) i) M.omega := by
  have e := (tab_spec (widerDomain M d) (V.ite ((V.root M).eq (V.const M.empty))
    (V.const (0 : N M).v) (Num.norm ((V.const f).rd (V.root M))).s.v)).2
  have categor (i) (hi : M.mem i (widerDomain M d)) : i = M.empty ∨ M.mem i d :=
    ((extra_split no).1 i).mp hi |>.elim (fun h => .inl ((singleton_iff _ _).mp h)) .inr
  have err (i) (hi : M.mem i d) : i ≠ M.empty := fun e => no (e ▸ hi)
  constructor
  · intro i j id jd eq
    unfold widerNumber at eq
    rw [e _ id,e _ jd] at eq
    rcases categor i id with rfl|hi <;> rcases categor j jd with rfl|hj
    · rfl
    · rw [ite_eq_left rfl,ite_eq_right (err j hj)] at eq
      exact (sn _ (N.ext eq.symm)).elim
    · rw [ite_eq_right (err i hi),ite_eq_left rfl] at eq
      exact (sn _ (N.ext eq)).elim
    · rw [ite_eq_right (err i hi),ite_eq_right (err j hj)] at eq
      have he := injS (N.ext eq)
      exact fi _ _ hi hj (congrArg N.v ((asN_v (⟨_,fn' _ hi⟩ : N M)).symm.trans
        (he.trans (asN_v (⟨_,fn' _ hj⟩ : N M)))))
  · intro i id
    unfold widerNumber
    rw [e _ id]
    split
    · exact (0 : N M).ok
    · exact (S _).ok

end IU311Internal

#print axioms IU311Internal.raw_tail
#print axioms IU311Internal.widerNumber_spec
