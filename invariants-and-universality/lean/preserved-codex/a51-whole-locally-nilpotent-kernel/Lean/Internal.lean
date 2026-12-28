module

public import Schedule

/-!
A polynomial quantitative horizontal barrier inside any larger
finitely generated nilpotent group. The number of layers is fixed
before the larger group or either test is given.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [Countable G]
  {d s t h : ℕ} {m : Scheme G d} {ν : Scheme G h}
  {f : Vec h → Vec d} {S T F V : Set G}

theorem Scheme.sweepRate (m : Scheme G d) (ν : Scheme G h) (ha : BorelAction G X)
    (p : Regular (axes h) f) (eq : ∀ z, m.eval (f z) = ν.eval z) :
    ∃ k s₀ : ℕ, 0 < k ∧ ∀ s ≥ s₀, 2 ≤ s →
      ∀ {S T : Set G}, Test S → Test T → S ⊆ ball ν s → S ⊆ ball m s → T ⊆ ball m s →
        Sweep m S T (3*h+1) X s (s^k) := by
  obtain ⟨l,H,loc⟩ := m.localBound ν X p eq
  obtain ⟨a,pk⟩ := m.pack
  obtain ⟨b,_,next⟩ := m.enlarge 40
  obtain ⟨c,_,out⟩ := m.rectRate
  let P := packing d + 1
  let N := a+b+l+1
  let K := cap d P N
  have n : 0 < N := by unfold N; omega
  have large : a < N := by unfold N; omega
  have step : b ≤ N := by unfold N; omega
  have thick : l ≤ N := by unfold N; omega
  obtain ⟨s₀,z⟩ := loc K
  let k := K*H+K*c+1
  refine ⟨k,s₀,Nat.succ_pos _,?_⟩
  intro s low two S T hs ht h₁ h₂ h₃
  let E := fun i => (plan P N s i : Width d)
  let B := rect m (E (2*P))
  let D := fun j => rect m (E (2*j))
  let U := fun j => rect m (E (2*j+1))
  have win (i) (hi : i ≤ 2*P) : Window s (s^K) (E i) (E (2*P)) := planWindow two n hi
  have u : Stages S T B D U (good m s (s^k) : Set X) P (3*h+1) := by
    refine ⟨fun i _ => ?_,fun i hi => ?_,fun i _ => ?_,fun _ _ => rectTest _ _,
      fun i _ => ?_,fun i hi o ho => ?_⟩
    · have inside := rectBall m (planLow (d := d) two n P (2*i))
      exact ⟨hs,ht,rectTest _ _,h₂.trans inside,h₃.trans inside⟩
    · exact rectMono m (win _ (by omega)).wide
    · exact rectMono m (fun _ => planLe two n le_rfl (by omega))
    · exact next _ _ (fun j => two.trans (planLow two n P (2*i+1) j))
        (planThrough two n P (2*i+1)) (planNext two n step (by omega))
    · exact z (win _ (by omega)) low le_rfl hs h₁ _ (planNext two n thick (by omega))
        _ (by rw [← pow_mul]; exact power_up two (by unfold k; omega)) o ho
  have pack := pk _ (planSpaced (d := d) two large (Nat.succ_pos (packing d)))
  intro A W V sub built
  obtain ⟨Z,t⟩ := process ha (measGood ha _ _ _) (rectTest m _) pack u
    (built.enlarge Subset.rfl (sub.trans (rectBall m (planLow two n P 0))))
  refine ⟨Z,D P,?_,t⟩
  have v := win (2*P) le_rfl
  exact (out _ v.top _ v.high).1.trans
    (ball_mono (by rw [← pow_mul]; exact power_up two (by unfold k; omega)))

omit [Countable G] in
theorem Scheme.within (m : Scheme G d) (hf : F.Finite) (sub : F ⊆ (m.image : Set G)) :
    ∃ e : ℕ, ∀ r : ℕ, 2 ≤ r → F^r ⊆ ball m (r^e) := by
  obtain ⟨s,h⟩ := m.ball_of_fin hf sub
  obtain ⟨_,v⟩ := estimate m
  obtain ⟨l,b⟩ := v.wordRate
  obtain ⟨e,u⟩ := (Controlled.id.add (.const s)).power l
  refine ⟨e,fun r hr => ?_⟩
  exact (pow_subset_pow_left (h.trans (ball_mono (Nat.le_add_left s r)))).trans
    ((b (by omega) (Nat.le_add_right _ _)).trans (ball_mono (u r hr)))

theorem internal (m : Scheme G d) (ν : Scheme G h) (ha : BorelAction G X)
    (p : Regular (axes h) f) (eq : ∀ z, m.eval (f z) = ν.eval z)
    (hf : F.Finite) (f₁ : F ⊆ (ν.image : Set G)) (f₂ : F ⊆ (m.image : Set G))
    (hv : V.Finite) (v : V ⊆ (m.image : Set G)) :
    ∃ e : ℕ, ∀ r : ℕ, 2 ≤ r → ∀ {S T : Set G}, Test S → Test T → S ⊆ F^r → T ⊆ V^r →
      ∃ W : Fin (3*h+1) → Set X, Weiss.Barrier S T (r^e) univ W := by
  obtain ⟨k,s₀,pk,u⟩ := m.sweepRate ν ha p eq
  obtain ⟨a,ua⟩ := ν.within hf f₁
  obtain ⟨b,ub⟩ := m.within hf f₂
  obtain ⟨c,uc⟩ := m.within hv v
  let z (r : ℕ) := r+s₀+r^a+r^b+r^c
  have w : Controlled z :=
    (((Controlled.id.add (.const s₀)).add (Controlled.id.power a)).add
      (Controlled.id.power b)).add (Controlled.id.power c)
  obtain ⟨e,lim⟩ := (((Controlled.const 2).mul (w.power (k^(d+1)))).add (.const 1)).power d
  refine ⟨e,?_⟩
  intro r hr S T hs ht step amb
  have top : 2 ≤ z r := by unfold z; omega
  have run (s : ℕ) (g : z r ≤ s) : Sweep m S T (3*h+1) X s (s^k) := by
    unfold z at g
    exact u s (by omega) (by omega) hs ht
      (step.trans ((ua r hr).trans (ball_mono (by omega))))
      (step.trans ((ub r hr).trans (ball_mono (by omega))))
      (amb.trans ((uc r hr).trans (ball_mono (by omega))))
  obtain ⟨D,le,W,v⟩ := sweeps m k top pk run
  have t := le.trans (lim r hr)
  exact ⟨W,v.measurable,v.sub,fun i => (v.cut i).weaken t,v.rest.weaken t⟩

end Weiss.Box
