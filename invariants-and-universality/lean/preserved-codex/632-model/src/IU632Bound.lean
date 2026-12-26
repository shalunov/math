import IU632Prefix
import IU632Compose

open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

theorem cp_mono {a b c d : N M} (h : a ≤ c) (k : b ≤ d) : cp a b ≤ cp c d :=
  ll (monoL b (monoT (ll (monoL b h) (monoR c k)))) (monoR _ k)

def bound (n : N M) := tab n (fun _ => 1)

theorem num_bound {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} (h : Num A i) :
    Num A (fun a => bound (i a)) :=
  h.tab (FnV.fixed (graph_exists (by fd)))

theorem bound_tab (r : Real M) (n : N M) : tab n (bit r) ≤ bound n := by
  apply cp_mono (refl n)
  have h : Inside (M:=M) (fun _ => 1) := graph_exists (by fd)
  apply D.ind (r:=fun i => stack (bit r) i ≤ stack (fun _ => 1) i) _ _ _ n
  · obtain ⟨f,he⟩ := bitIn r
    rw [← he.fun_eq]
    unfold stack
    fw
  · exact .inl ((iter_zero _ (s:=fun i w => cp (bit r i) w)
      (fun a b => ((FnV.fixed (bitIn r)).call a).cp b)).trans
      (iter_zero _ (s:=fun (_ : N M) w => cp 1 w)
        (fun _ b => (Num.const _).cp b)).symm)
  · intro i e
    rw [stack_s (bitIn r),stack_s h]
    apply cp_mono _ e
    rcases bit_cases r i with a|a
    · rw [a]; exact zle _
    · rw [a]; exact refl _

theorem tab_eq {r s : Real M} {n : N M} (h : Ag r s n) : tab n (bit r) = tab n (bit s) := by
  have t (i) : i ≤ n → stack (bit r) i = stack (bit s) i := by
    apply D.ind (r:=fun i => i ≤ n → stack (bit r) i = stack (bit s) i) _ _ _ i
    · rw [← (bitIn r).graph.fun_eq,← (bitIn s).graph.fun_eq]
      unfold stack
      fw
    · intro _
      have e (x : Real M) : stack (bit x) 0 = 0 :=
        iter_zero _ (s:=fun i w => cp (bit x i) w) (fun a b => ((FnV.fixed (bitIn x)).call a).cp b)
      rw [e,e]
    · intro j ih hj
      rw [stack_s (bitIn r),stack_s (bitIn s),h j (Sle.mp hj),ih (.inr (Sle.mp hj))]
  exact congrArg (cp n) (t n (refl _))

theorem acts_of_rv {X : Real M → Real M} (d : RV (base M) (fun z => X (view M z))) : Acts X := by
  obtain ⟨g,hg,e⟩ := graph_exists_on (cantor M) (B:=fun x => M.mem x (cantor M)) d.v
    (fun a _ => (M.power_spec _ _).mpr (X (view M a)).sub)
  refine ⟨g,fun x => ?_⟩
  rw [read_spec hg (e _ ((M.power_spec _ _).mpr x.sub)),view_eq,view_eq]

end InvariantsUniversality.Chapter6.InternalJ
