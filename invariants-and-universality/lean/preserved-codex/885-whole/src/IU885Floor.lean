import IU885Weights
/-! A common positive reciprocal inside the same model for every positive
event of a finite bank, with a separate empty-bank witness. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open IU822Internal.Fair (Q)
variable {I A x ρ Q' p W : M}

theorem up_recip {a b : Amount M} (ha : 0 < a) (hb : 0 < b)
    (u : IU845.UnitCut ωₘ x) (g : edge x (1 : Amount M).val a.val) (l : a ≤ b) :
    edge x (1 : Amount M).val b.val := by
  apply edge_iff.mpr
  refine price_down (r:=⟨1,b,hb⟩) (t:=⟨1,a,ha⟩) u (edge_iff.mp g) ?_
  change 1*a ≤ 1*b
  simpa only [one_mul] using l

theorem small_recip (u : IU845.UnitCut ωₘ x) (h : ¬IU845.EmptySet x) :
    ∃ b : Amount M, 0 < b ∧ edge x (1 : Amount M).val b.val := by
  obtain ⟨p,v⟩ : ∃ p, p ∈ₘ x := Classical.byContradiction (fun r => h (fun p e => r ⟨p,e⟩))
  obtain ⟨q,a,b⟩ := (u.2 _ (u.1 _ v)).mp v
  obtain ⟨r,rfl,_⟩ := frac822 (u.1 _ v)
  obtain ⟨s,rfl,_⟩ := frac822 (u.1 _ a)
  obtain ⟨d,hd,l⟩ := Q.recip_small (lt_of_le_of_lt r.nonneg ((less_price r s).mp b))
  exact ⟨d,hd,edge_iff.mpr (price_down u a l.le)⟩

def Bank (ρ I : M) := KFin I ∧ ∀ A, A ∈ₘ I → ∃ x, edge ρ A x

def FloorAt (ρ I b : M) := b ∈ₘ ωₘ ∧ ∅ₘ ∈ₘ b ∧
  ∀ A, A ∈ₘ I → ∀ x, edge ρ A x → ¬IU845.EmptySet x → edge x (1 : Amount M).val b

theorem floor_bound (h : RepresentativeLaw Q' p W ρ) (m : Bank ρ I) :
    ∃ b : Amount M, 0 < b ∧ FloorAt ρ I b.val := by
  have z : (0 : Amount M).val = ∅ₘ :=
    IU822Internal.zf_zero_unique (zf822 M) (Num.is_zero (zf822 M)) zero
  have base : FloorAt ρ ∅ₘ (1 : Amount M).val :=
    ⟨nat822.mp (1 : Amount M).ok,z ▸ (show (0 : Amount M).val ∈ₘ (1 : Amount M).val from
      (0 : Amount M).less_next),fun a e => (zero _ e).elim⟩
  by_cases no : I = ∅ₘ
  · exact ⟨1,zero_lt_one,no.symm ▸ base⟩
  let P := fun U => ∃ b, FloorAt ρ U b
  suffices r : P I by
    obtain ⟨b,f⟩ := r
    exact ⟨⟨b,nat822.mpr f.1⟩,show (0 : Amount M).val ∈ₘ b by rw [z]; exact f.2.1,f⟩
  refine kfin_ind m.1 P (by iu884_formula) ⟨_,base⟩ ?_
  rintro U A V _ ha j ⟨b,t⟩
  let a : Amount M := ⟨b,nat822.mpr t.1⟩
  have pa : 0 < a := show (0 : Amount M).val ∈ₘ b by rw [z]; exact t.2.1
  obtain ⟨x,g⟩ := m.2 _ ha
  by_cases e : IU845.EmptySet x
  · refine ⟨b,t.1,t.2.1,fun B i y w k => ?_⟩
    rcases (j _).mp i with u|rfl
    · exact t.2.2 _ u _ w k
    · exact (k (h.law.1.uniq g w ▸ e)).elim
  obtain ⟨c,pc,r⟩ := small_recip (h.law.1.pair g).2 e
  have l := add_pos pa pc
  refine ⟨(a+c).val,nat822.mp (a+c).ok,?_,fun B i y w k => ?_⟩
  · rw [←z]
    exact l
  rcases (j _).mp i with u|rfl
  · exact up_recip pa l (h.law.1.pair w).2 (t.2.2 _ u _ w k) (le_add_of_nonneg_right pc.le)
  · obtain rfl := h.law.1.uniq w g
    exact up_recip pc l (h.law.1.pair g).2 r (le_add_of_nonneg_left pa.le)

