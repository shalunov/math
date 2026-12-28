import IU13BRankClockSort

namespace IU13B1.RankClock
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}

open IU13B1.Clock IU13B2.Dyadic
variable {i₂ i₃ y₀ y₁ y₂ W₀ W₁ W₂ j₀ j₁ f₁ f₂ φ χ l τ ψ σ θ : M.obj}


def After (M : ZFCModel.{0}) (o s x : M.obj) :=
  ∃ j, M.mem o j ∧ M.atPair s j x

def Layout (M : ZFCModel.{0}) (o s n g : M.obj) :=
  ∀ x, After M o s x ↔ ∃ j, M.mem j n ∧ M.atPair g j x

theorem least (n' : M.mem n M.omega) (e' : n ≠ M.empty) : M.mem M.empty n := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 n' with y|y|y
  · exact (e' y.symm).elim
  · exact y
  exact (M.laws.empty_spec _ y).elim

theorem row (o : M.Ordinal κ) (sub : M.sub X κ) (n' : M.mem n M.omega)
    (g' : M.Map g M.omega X) (inj : M.InjOn g M.omega)
    (hy : M.mem y X) (lt : ∀ j, M.mem j M.omega → M.mem y (M.app g j)) :
    ∃ s, Rising M s (M.succ n) X ∧ M.atPair s M.empty y ∧ Layout M M.empty s n g := by
  obtain ⟨_,r⟩ := M.relate (M.succ n) X (push n (push g (M.env y)))
    (fun t => (t 0 = t 2 ∧ t 1 = t 4) ∨ (M.mem (t 0) (t 2) ∧ M.atPair (t 3) (t 0) (t 1)))
    (by int16410)
  change M.Rel _ _ _ (fun j z => (j = n ∧ z = y) ∨ (M.mem j n ∧ M.atPair g j z)) at r
  have nat := M.omega_ord.1 _ n'
  obtain ⟨f,m,e⟩ := select r (by
    intro j hj
    rcases (M.mem_succ _ _).mp hj with h|rfl
    · exact ⟨_,(g'.2 _ (nat _ h)).1,.inr ⟨h,(g'.2 _ (nat _ h)).2⟩⟩
    exact ⟨_,hy,.inl ⟨rfl,rfl⟩⟩)
  have fresh (j) (h : M.mem j M.omega) : M.app g j ≠ y :=
    fun eq => not_self M y (eq ▸ lt _ h)
  have init : M.app f n = y := ((e _ ((M.mem_succ _ _).mpr (.inr rfl))).resolve_right
    (fun l => not_self M _ l.1)).2
  have fg (j) (h : M.mem j n) : M.app g j = M.app f j :=
    map_at g' ((e _ ((M.mem_succ _ _).mpr (.inl h))).resolve_left
      (fun l => not_self M _ (l.1 ▸ h))).2
  have one : M.InjOn f (M.succ n) := by
    intro i j hi hj eq
    rcases (M.mem_succ _ _).mp hi with a|rfl <;> rcases (M.mem_succ _ _).mp hj with b|rfl
    · exact inj _ _ (nat _ a) (nat _ b) ((fg _ a).trans (eq.trans (fg _ b).symm))
    · exact (fresh _ (nat _ a) ((fg _ a).trans (eq.trans init))).elim
    · exact (fresh _ (nat _ b) ((fg _ b).trans (eq.symm.trans init))).elim
    rfl
  have sn := M.laws.infinity.1.2 _ n'
  obtain ⟨s,rs,q⟩ := sorted o sn (widen m sub) one
  have range (j) (h : M.mem j (M.succ n)) :=
    (q _).mp ⟨j,h,rfl⟩
  have low := first_mem n'
  obtain ⟨j,hj,h⟩ := (q y).mpr ⟨n,(M.mem_succ _ _).mpr (.inr rfl),init⟩
  have sy : M.app s M.empty = y := by
    by_cases t : j = M.empty
    · exact t ▸ h
    have less := rs.2 _ _ _ _ (rs.1.2 _ low).2 (rs.1.2 _ hj).2
      (least (M.omega_ord.1 _ sn _ hj) t)
    obtain ⟨k,hk,eq⟩ := range M.empty low
    rw [h,←eq] at less
    rcases (M.mem_succ _ _).mp hk with a|rfl
    · rw [←fg _ a] at less
      exact (not_self M _ (o.2.1 _ (sub _ (g'.2 _ (nat _ a)).1) _ (lt _ (nat _ a)) _ less)).elim
    rw [init] at less
    exact (not_self M _ less).elim
  refine ⟨s,⟨⟨rs.1.1,?_⟩,rs.2⟩,sy ▸ (rs.1.2 _ low).2,?_⟩
  · intro i hi
    obtain ⟨k,hk,eq⟩ := range i hi
    exact ⟨eq ▸ (m.2 _ hk).1,(rs.1.2 _ hi).2⟩
  intro x
  constructor
  · rintro ⟨i,hi,e₀⟩
    have i' := (pair_domain rs.1 e₀).1
    obtain ⟨k,hk,eq⟩ := range _ i'
    rw [map_at rs.1 e₀] at eq
    rcases (M.mem_succ _ _).mp hk with a|rfl
    · exact ⟨k,a,((fg _ a).trans eq) ▸ (g'.2 _ (nat _ a)).2⟩
    have l := rs.2 _ _ _ _ (rs.1.2 _ low).2 e₀ hi
    rw [sy,←eq,init] at l
    exact (not_self M _ l).elim
  rintro ⟨k,hk,k'⟩
  obtain ⟨i,i',e'⟩ := (q x).mpr ⟨k,(M.mem_succ _ _).mpr (.inl hk),
    (fg _ hk).symm.trans (map_at g' k')⟩
  refine ⟨i,least (M.omega_ord.1 _ sn _ i') ?_,e' ▸ (rs.1.2 _ i').2⟩
  rintro rfl
  exact fresh _ (nat _ hk) ((map_at g' k').trans (e'.symm.trans sy))

end IU13B1.RankClock
