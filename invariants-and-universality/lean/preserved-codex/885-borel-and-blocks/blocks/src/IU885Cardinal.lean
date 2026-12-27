import IU885Law
import IU844Power

/-! Recursive doubling counts exactly the subsets of the internal ordinal.
No external standardness is used in the finite-cardinal comparison. -/
namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind IU822Internal.DiagProb
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {a b c d n p q : M}
attribute [local instance] IU845.Join.same

noncomputable def arithmetic (M : Type u) [lang.Structure M] [ZF M] : IU844.Arithmetic M :=
  ⟨ωₘ,∅ₘ,num 1,IU845.Join.sameZF (IU851.Join.host (model M)),
    IU851.Join.sameOmega (model M),zero,mem_succ _⟩

theorem size_iff (h : a ∈ₘ ωₘ) : IU845.Equinum p a ↔
    IU844.Size p (⟨a,h⟩ : IU844.Num (arithmetic M)) := by
  have Z := IU851.Join.host (model M)
  exact ⟨fun e => IU845.Join.equip.mp (e.sym Z),
    fun e => (IU845.Join.equip.mpr e).sym Z⟩

theorem double_size (ha : a ∈ₘ ωₘ) (t : IU822Internal.add a a b)
    (e : IU845.Equinum p a) (h : IU845.Power n p) (k : IU845.Power (succ n) q) :
    IU845.Equinum q b := by
  have hb := nat822.mp t.nat.2.2
  let x : IU844.Num (arithmetic M) := ⟨a,ha⟩
  let y : IU844.Num (arithmetic M) := ⟨b,hb⟩
  have m : x+x = y := IU844.Num.add_eq x x y
    ((IU845.Join.add (w:=(ωₘ : M)) (n:=b) hb).mp ((add_agree ha ha).mpr t))
  have u : IU844.Size q (x+x) := ((size_iff ha).mp e).powStep h k
    (mem_irrefl n) (mem_succ _)
  rw [m] at u
  exact (size_iff hb).mpr u

theorem power_zero_size (h : IU845.Power (∅ₘ : M) p) : IU845.Equinum p (num 1) := by
  apply (size_iff (num_nat 1)).mpr
  change IU844.Size p (1 : IU844.Num (arithmetic M))
  refine IU844.Size.singleton ∅ₘ fun x => (h x).trans ⟨fun t => no_empty t,?_⟩
  rintro rfl
  exact sub_self _

set_option maxHeartbeats 4000000 in
theorem power_count (h : twoPower n d) : IU845.Equinum (power n) d := by
  obtain ⟨hn,_,m,F,D,z,o,k,g,u,v,e,t,l⟩ := h
  obtain rfl := IU822Internal.zf_zero_unique (zf822 M) u zero
  obtain rfl := succ_eq v
  obtain rfl := succ_eq k
  have j := graph822.mp g
  have hw := nat822.mp hn
  have r : ∀ i, i ∈ₘ ωₘ → i ∈ₘ succ n → ∀ a p,
      edge F i a → IU845.Power i p → a ∈ₘ ωₘ ∧ IU845.Equinum p a := by
    refine omega_induction (fun i => i ∈ₘ succ n → ∀ a p,
      edge F i a → IU845.Power i p → a ∈ₘ ωₘ ∧ IU845.Equinum p a)
      (by iu884_formula) ?_ ?_
    · intro _ a p y h
      obtain rfl := j.2.2 _ _ _ y (app822.mp e)
      exact ⟨num_nat 1,power_zero_size h⟩
    intro i hi ih m b q y h
    have s : i ∈ₘ n := by
      rcases (mem_succ _ _).mp m with w|w
      · exact nat_trans _ hw _ w _ (successor_mem i)
      · exact w ▸ successor_mem i
    obtain ⟨i',a,b',e',f,f',t'⟩ := l i s
    obtain rfl := succ_eq e'
    obtain rfl := j.2.2 _ _ _ y (app822.mp f')
    have w : IU845.Power i (power i) := (model M).power_spec _
    have a' := ih ((mem_succ _ _).mpr (.inl s)) _ _ (app822.mp f) w
    exact ⟨nat822.mp t'.nat.2.2,double_size a'.1 t' a'.2 w h⟩
  exact (r n hw (successor_mem _) _ _ (app822.mp t) ((model M).power_spec n)).2
end InvariantsUniversality.Internal884.Q885.Transfer
