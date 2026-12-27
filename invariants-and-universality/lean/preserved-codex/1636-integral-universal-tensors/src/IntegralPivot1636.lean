import IntegralFree1636

/-! A local echelon basis for the image under multiplication.
At each pivot minimize the positive leading coefficient, then the
ordinal of a lift. Both minima must persist under strengthening. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1645
open scoped Classical
variable {A J : Type} [CompleteBooleanAlgebra A] {p q : A}
    {G : GroupName A lam} {h : G.abelian ⊤} {s : Permits A V} {n : ℕ}

theorem active.add {s : Permits A J} {u v : Word J} (hu : active s p u) (hv : active s p v) :
    active s p (u + v) :=
  fun i hi => (Finset.mem_union.mp (Finsupp.support_add hi)).elim (hu i) (hv i)

theorem active.scale {s : Permits A J} {u : Word J} (hu : active s p u) (k : ℤ) :
    active s p (k • u) := fun i hi => hu i (Finsupp.support_smul hi)

namespace Sec
abbrev Pivot := V × V

def leads (i : V) (u : Word V) : Prop := ∀ l ∈ u.support, l ≤ i

structure Lift (h : G.abelian ⊤) (s : Permits A V) (n : ℕ)
    (p : A) (i j : V) (u : Word V) : Prop where
  live : active s p u
  pos : 0 < u i
  lead : leads i u
  eq : restrict p (n • gen h j) = restrict p (eval (gen h) u)

structure Best (h : G.abelian ⊤) (s : Permits A V) (n : ℕ)
    (p : A) (i j : V) (u : Word V) : Prop extends Lift h s n p i j u where
  minimal : ∀ q : A, ⊥ < q → q ≤ p → ∀ j' w, Lift h s n q i j' w →
    u i ≤ w i ∧ (u i = w i → j ≤ j')

variable {i j : V} {u : Word V}

theorem Best.down (hb : Best h s n p i j u) (hqp : q ≤ p) : Best h s n q i j u :=
  ⟨⟨hb.live.down hqp,hb.pos,hb.lead,(action h).eq_down hqp hb.eq⟩,
    fun _ hr hrq => hb.minimal _ hr (hrq.trans hqp)⟩

theorem Best.unique {k : V} {v : Word V} (hb : Best h s n p i j u)
    (hc : Best h s n p i k v) (hp : ⊥ < p) : j = k := by
  obtain ⟨e,f⟩ := hb.minimal _ hp le_rfl _ _ hc.toLift
  obtain ⟨e',f'⟩ := hc.minimal _ hp le_rfl _ _ hb.toLift
  exact le_antisymm (f (le_antisymm e e')) (f' (le_antisymm e' e))

theorem minimize (hp : ⊥ < p) (hw : Lift h s n p i j u) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ k v, Best h s n q i k v := by
  let P := fun (a : ℕ) k => ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ v,
    Lift h s n q i k v ∧ (v i).toNat = a
  have hex : ∃ a, ∃ k, P a k := ⟨_,j,p,hp,le_rfl,u,hw,rfl⟩
  obtain ⟨k,hk,hl⟩ := (wellFounded_lt (α := V)).has_min {k | P (Nat.find hex) k}
    (Nat.find_spec hex)
  obtain ⟨q,hq,hqp,v,hv,he⟩ := hk
  refine ⟨q,hq,hqp,k,v,hv,?_⟩
  intro r hr hrq l w hw'
  have hl' : P (w i).toNat l := ⟨r,hr,hrq.trans hqp,w,hw',rfl⟩
  have kle := Nat.find_min' hex ⟨l,hl'⟩
  have pos := hv.pos
  have pos' := hw'.pos
  refine ⟨by omega,fun heq => le_of_not_gt (hl l ?_)⟩
  change P (Nat.find hex) l
  rwa [← he,heq]

theorem pivot_exists {x : Sec h} (hp : ⊥ < p) (hu : active s p u)
    (hi : i ∈ u.support) (hl : leads i u)
    (he : restrict p (n • x) = restrict p (eval (gen h) u)) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ k v, Best h s n q i k v := by
  have ne := Finsupp.mem_support_iff.mp hi
  obtain ⟨z,hz⟩ : ∃ z : ℤ, 0 < z * u i := by
    rcases lt_or_gt_of_ne ne with hu' | hu'
    · exact ⟨-1,by simpa⟩
    · exact ⟨1,by simpa⟩
  obtain ⟨r,hr,hrp,k,hk⟩ := locate (z • x) hp
  have hlift : Lift h s n r i k (z • u) := by
    refine ⟨hu.scale z |>.down hrp,hz,fun l hl' => hl l (Finsupp.support_smul hl'),?_⟩
    have he' : restrict r (n • x) = restrict r (eval (gen h) u) := (action h).eq_down hrp he
    rw [map_nsmul,← hk,map_zsmul,smul_comm n z,← map_nsmul,he',map_zsmul,map_zsmul]
  obtain ⟨q,hq,hqr,rest⟩ := minimize hr hlift
  exact ⟨q,hq,hqr.trans hrp,rest⟩

theorem reduce {x : Sec h} {v : Word V} (hb : Best h s n p i j v) (hp : ⊥ < p)
    (hu : active s p u) (hl : leads i u)
    (he : restrict p (n • x) = restrict p (eval (gen h) u)) :
    ∃ k : ℤ, ∃ w, active s p w ∧ (∀ l ∈ w.support, l < i) ∧
      restrict p (n • (x - k • gen h j)) = restrict p (eval (gen h) w) := by
  let k := u i / v i
  let w := u - k • v
  have ha : active s p w := hu.sub (hb.live.scale k)
  have hl' : leads i w := fun l h' => (Finset.mem_union.mp (Finsupp.support_sub h')).elim
    (hl l) (fun hv => hb.lead l (Finsupp.support_smul hv))
  have he' : restrict p (n • (x - k • gen h j)) = restrict p (eval (gen h) w) := by
    dsimp only [w]
    rw [smul_sub,smul_comm n k,map_sub,he,map_zsmul,hb.eq,map_sub,map_zsmul,map_sub,map_zsmul]
  have hzero : w i = 0 := by
    have e : w i = u i % v i := by
      change u i - (u i / v i) * v i = _
      have := Int.ediv_mul_add_emod (u i) (v i)
      omega
    by_contra hne
    have hpos : 0 < w i := lt_of_le_of_ne (e.symm ▸ Int.emod_nonneg _ hb.pos.ne') (Ne.symm hne)
    obtain ⟨q,hq,hqp,l,hl''⟩ := locate (x - k • gen h j) hp
    have he'' : restrict q (n • (x - k • gen h j)) = restrict q (eval (gen h) w) :=
      (action h).eq_down hqp he'
    rw [map_nsmul,hl'',← map_nsmul] at he''
    exact (Int.emod_lt_of_pos _ hb.pos).not_ge (e ▸
      (hb.minimal q hq hqp l w ⟨ha.down hqp,hpos,hl',he''⟩).1)
  exact ⟨k,w,ha,fun l hlw => lt_of_le_of_ne (hl' l hlw)
    (fun e => Finsupp.mem_support_iff.mp hlw (e.symm ▸ hzero)),he'⟩
end Sec
end IU.Model1636.Integral
