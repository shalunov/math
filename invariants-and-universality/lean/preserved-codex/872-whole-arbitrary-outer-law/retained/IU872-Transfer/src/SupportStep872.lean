import Transfer872

/-!
The every-map clause, in the strengthened form used by the frozen
endpoint. A single incidence relation K ⊆ I × J codes all supports.
The second sample in the resampling test is one fresh row.
-/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)

def DisjointRows (K : V) := ∀ i j k, M.App K i j → M.App K i k → j = k
def EmptyBlock (J K L : V) := ∀ j, M.E j L ↔ M.E j J ∧ ¬ ∃ i, M.App K i j
def Column (I K j C : V) := ∀ i, M.E i C ↔ M.E i I ∧ M.App K i j
def Finite (C : V) := ∃ n e, M.E n M.N ∧ M.Injects e C n
def Agrees (i z t w : V) := M.App w i t ∧ ∀ j, ¬ j = i → ∀ v, M.App z j v ↔ M.App w j v
def Output (f s x j d : V) := ∃ y, M.App f (M.op s x) y ∧ M.App y j d
def Changes (g f s z w j : V) :=
  ∃ x x' d d', M.App g z x ∧ M.App g w x' ∧
    M.Output f s x j d ∧ M.Output f s x' j d' ∧ ¬ d = d'

namespace Model
variable {M} (h : M.Model) {I J S U D q a b K L C i j t z : V}

/-- The graph of a replacement row exists internally. -/
theorem update_exists (hz : M.IsFun z I h.tape) (hi : M.E i I) (ht : M.E t h.tape) :
    ∃ w, M.IsFun w I h.tape ∧ M.Agrees i z t w ∧
      ∀ w', M.IsFun w' I h.tape → M.Agrees i z t w' → w' = w := by
  let P := fun j y => (j = i ∧ y = t) ∨ (¬ j = i ∧ M.App z j y)
  have tot : ∀ j, M.E j I → ∃ y, M.E y h.tape ∧ P j y ∧ ∀ v, M.E v h.tape → P j v → v = y := by
    intro j hj
    by_cases e : j = i
    · exact ⟨t,ht,.inl ⟨e,rfl⟩,fun _ _ r => (r.resolve_right (fun u => u.1 e)).2⟩
    · obtain ⟨y,hy,zy,uy⟩ := hz.2 j hj
      exact ⟨y,hy,.inr ⟨e,zy⟩,fun v _ r => uy v (r.resolve_left (fun u => e u.1)).2⟩
  obtain ⟨w,fw,ew⟩ := h.function I h.tape P (by unfold P; zf_form) tot
  have wt := (ew i t).mpr ⟨hi,ht,.inl ⟨rfl,rfl⟩⟩
  have keep (j) (ne : ¬ j = i) (v) : M.App z j v ↔ M.App w j v := by
    rw [ew]
    exact ⟨fun r => ⟨(h.app_mem hz r).1,(h.app_mem hz r).2,.inr ⟨ne,r⟩⟩,
      fun r => (r.2.2.resolve_left (fun u => ne u.1)).2⟩
  refine ⟨w,fw,⟨wt,keep⟩,fun w' fw' e => h.fun_ext fw' fw ?_⟩
  intro j _ v wv
  by_cases eq : j = i
  · subst j
    exact (h.app_unique fw' e.1 wv) ▸ wt
  · exact (keep j eq v).mp ((e.2 j eq v).mpr wv)

/-- First position in each nonempty column. Separation builds the whole
injection, including when its domain is empty. -/
theorem choose_rows (hi : M.Sub I M.N) (hk : M.Sub K (h.prod I J))
    (disj : M.DisjointRows K) (hl : M.EmptyBlock J K L) :
    ∃ R e, M.Diff J L R ∧ M.Injects e R I ∧ ∀ j i, M.App e j i → M.App K i j := by
  obtain ⟨R,hr⟩ := h.sep J (fun j => ¬ M.E j L) (by zf_form)
  let P := fun j i => M.App K i j ∧ ∀ x, M.E x i → ¬ M.App K x j
  have tot : ∀ j, M.E j R → ∃ i, M.E i I ∧ P j i ∧ ∀ x, M.E x I → P j x → x = i := by
    intro j hj
    obtain ⟨jJ,jL⟩ := (hr _).mp hj
    obtain ⟨a,aj⟩ := Classical.byContradiction (p := ∃ i, M.App K i j)
      (fun no => jL ((hl _).mpr ⟨jJ,no⟩))
    have dom (x) (xj : M.App K x j) := (h.op_mem.mp (hk _ xj)).1
    obtain ⟨B,f⟩ := h.sep I (fun x => M.App K x j) (by zf_form)
    obtain ⟨i,ib,low⟩ := h.foundation ⟨a,(f _).mpr ⟨dom _ aj,aj⟩⟩
    obtain ⟨ii,ij⟩ := (f _).mp ib
    have m (x) (le : M.E x i) (xj : M.App K x j) :=
      low x le ((f _).mpr ⟨dom _ xj,xj⟩)
    refine ⟨i,ii,⟨ij,m⟩,fun x xi p => ?_⟩
    rcases h.compare_nat (hi _ ii) (hi _ xi) with u|u
    · exact (p.2 _ u ij).elim
    · exact (h.succ.mp u).resolve_left (fun v => m x v p.1)
  obtain ⟨e,he,ev⟩ := h.function R I P (by unfold P; zf_form) tot
  have k (j i) (t : M.App e j i) := ((ev _ _).mp t).2.2.1
  exact ⟨R,e,hr,⟨he,fun _ _ _ x y => disj _ _ _ (k _ _ x) (k _ _ y)⟩,k⟩

end Model
end IU872.ZF.Ops
