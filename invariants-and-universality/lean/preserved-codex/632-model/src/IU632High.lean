import IU632Chart
import IU632Lex
import IU632Sum

/-! One and two free quotient entries share a single ordered vector.
A slot is either an actual ordinal or one of the two free-row labels. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

theorem no_cycle {x y : M.obj} (h : M.mem x y) (k : M.mem y x) : False := by
  obtain ⟨z,hz,l⟩ := M.foundation (M.pair x y)
    (fun e => M.empty_spec x (e ▸ (M.pair_spec x y x).mpr (.inl rfl)))
  rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
  · exact l _ k ((M.pair_spec _ _ _).mpr (.inr rfl))
  · exact l _ h ((M.pair_spec _ _ _).mpr (.inl rfl))

def Ahead (n : N M) (κ W I x y z w : M.obj) :=
  ∃ t, M.mem t I ∧ M.mem (output n κ W t x y) (output n κ W t z w) ∧
    ∀ u, M.mem u I → Before M n u t → output n κ W u x y = output n κ W u z w

theorem ahead_def (n : N M) (κ W I : M.obj) : RowTest M (Ahead n κ W I) := by
  intro Γ A a b c d u v p q
  unfold Ahead Before
  repeat' first | with_reducible apply v_output | fo1

theorem ahead_asymm {n : N M} {κ W K I x y z w : M.obj}
    (hk : M.Ordinal K) (hI : ∀ t, M.mem t I ↔ Slot M n K t)
    (h : Ahead n κ W I x y z w) (g : Ahead n κ W I z w x y) : False := by
  obtain ⟨t,ht,a,b⟩ := h
  obtain ⟨u,hu,c,d⟩ := g
  rcases slot_linear hk ((hI _).mp ht) ((hI _).mp hu) with rfl|l|l
  · exact no_cycle a c
  · rw [d _ ht l] at a
    exact no_cycle a a
  · rw [b _ hu l] at c
    exact no_cycle c c

theorem high_constants (ad : AD M) {κ : M.obj} (hk : M.Ordinal κ) (hz : M.mem M.empty κ)
    (n : N M) (W : M.obj) :
    ∃ R, full M.mem R (quot M) ∧
      ∀ t, Slot M n (M.succ (M.succ κ)) t →
      ∃ α, M.mem α κ ∧ ∀ x y, M.mem x R → M.mem y R → x ≠ y → output n κ W t x y = α := by
  let K := M.succ (M.succ κ)
  have ho : M.Ordinal K := ordinal_succ (ordinal_succ hk)
  obtain ⟨I,hI⟩ := slot_set M n K
  obtain ⟨R,a,b,hR,_,_,u⟩ := row_swap ad (ahead_def n κ W I)
  refine ⟨R,hR,fun t ht => ⟨output n κ W t a b,project_mem hz _,?_⟩⟩
  intro x y hx hy ne
  have test := u _ _ hx hy ne
  apply Classical.byContradiction
  intro e
  obtain ⟨S,hS⟩ := sep (M:=M) I (p:=fun r => output n κ W r x y ≠ output n κ W r a b)
    (by repeat' first | with_reducible apply v_output | fo1)
  obtain ⟨r,hr,hmin⟩ := slot_min ho
    (fun r v => (hI r).mp (((hS r).mp v).1)) ⟨t,(hS t).mpr ⟨(hI t).mpr ht,e⟩⟩
  have before (s) (hs : M.mem s I) (l : Before M n s r) :
      output n κ W s x y = output n κ W s a b := by
    apply Classical.byContradiction
    intro neq
    exact hmin s ((hS s).mpr ⟨hs,neq⟩) l
  obtain ⟨hi,diff⟩ := (hS r).mp hr
  have tr := hk.2.2 (output n κ W r x y) (output n κ W r a b)
    (project_mem hz _) (project_mem hz _)
  rcases tr with eq|l|l
  · exact diff eq
  · have f : Ahead n κ W I x y a b := ⟨r,hi,l,before⟩
    exact ahead_asymm ho hI f (test.mp f)
  · have f : Ahead n κ W I a b x y := ⟨r,hi,l,fun s hs p => (before s hs p).symm⟩
    exact ahead_asymm ho hI f (test.mpr f)

end InvariantsUniversality.Chapter6.InternalJ
