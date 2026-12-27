import IU885Band

/-! Induction on the internal cardinal of a pattern family. The upper
bound is non-strict because the law uses strict lower cuts. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb IU822Internal.Fair
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {c f μ n D i a T v : M}
attribute [local instance] IU845.Join.same

theorem remove_word (hi : i ∈ₘ ωₘ) (s : IU845.Equinum D (succ i)) :
    ∃ w E, IU845.Equinum E i ∧ ¬ w ∈ₘ E ∧ ∀ x, x ∈ₘ D ↔ x ∈ₘ E ∨ x = w := by
  let j : IU844.Num (arithmetic M) := ⟨i,hi⟩
  have k : (j+1).val = succ i := succ_eq j.succ
  have t : IU844.Size D (j+1) := (size_iff (show (j+1).val ∈ₘ ωₘ from (j+1).mem)).mp
    (k.symm ▸ s)
  obtain ⟨w,E,b,h,u⟩ := t.remove
  exact ⟨w,E,(size_iff hi).mpr b,h,u⟩

def BudgetAt (μ n d i : M) := ∀ D T v, IU845.Equinum D i → Sub D (power n) →
  Band n D T → edge μ T v → ¬edge v i d

theorem Law.band_step (h : Law c f μ) (ad : AD M) (m : n ∈ₘ ωₘ)
    {d : Num (zf822 M)} (hd : 0 < d) (k : twoPower n d.val)
    (hi : i ∈ₘ ωₘ) (ih : BudgetAt μ n d.val i) : BudgetAt μ n d.val (succ i) := by
  intro D T v q j y l
  obtain ⟨w,E,s,e,u⟩ := remove_word hi q
  have hw := j w ((u _).mpr (.inr rfl))
  have b : w ∈ₘ power ωₘ := power_spec.mpr (sub_trans (power_spec.mp hw) (nat_sub _ m))
  have sub : Sub E (power n) := fun x t => j _ ((u _).mpr (.inl t))
  obtain ⟨A,p⟩ := make_band n E
  obtain ⟨B,r⟩ := (IU851.Join.host (model M)).cylinder (power ωₘ) n w
  obtain ⟨a,ja,_⟩ := h.graph.2 _ (p.borel m)
  obtain ⟨z,jb,_⟩ := h.graph.2 _ (cylinder_borel m b r)
  let t : Num (zf822 M) := ⟨i,nat822.mpr hi⟩
  let g : Price M := ⟨t,d,hd⟩
  let o : Price M := ⟨1,d,hd⟩
  let v' : Price M := ⟨t+1,d,hd⟩
  have x : ¬code g ∈ₘ a := fun e' => ih E A a s sub p ja (edge_iff.mpr e')
  have x' : ¬code o ∈ₘ z := fun e' => lt_irrefl o
    ((below_price o o).mp (((h.cylinder m k b r jb) _).mp e').2)
  have part := y.partition p r hw e u
  have bound := h.bound_union ad part.1 part.2 ja jb l g o v' x x' (Q.add_same t 1 hd).1
  have next : (t+1).val = succ i := by rw [t.succ_one]; exact succ_eq t.is_next
  intro en
  apply bound
  change op (t+1).val d.val ∈ₘ v
  rw [next]
  exact edge_iff.mp en

set_option maxHeartbeats 3500000 in
theorem Law.band_bound (h : Law c f μ) (ad : AD M) (m : n ∈ₘ ωₘ)
    {d : Num (zf822 M)} (hd : 0 < d) (k : twoPower n d.val)
    (hi : i ∈ₘ ωₘ) : BudgetAt μ n d.val i := by
  refine omega_induction (BudgetAt μ n d.val) (by iu884_formula) ?_
    (fun _ => h.band_step ad m hd k) _ hi
  intro D T v s _ b e j
  have z : IU845.EmptySet T := by
    intro x hx
    obtain ⟨_,w,t,_⟩ := (b _).mp hx
    obtain ⟨g,q,_⟩ := s
    obtain ⟨_,r⟩ := (map845 q).2.1 _ t
    exact zero _ ((map845 q).val r).2
  exact h.zero_value z e _ (edge_iff.mp j)
end InvariantsUniversality.Internal884.Q885.Transfer
