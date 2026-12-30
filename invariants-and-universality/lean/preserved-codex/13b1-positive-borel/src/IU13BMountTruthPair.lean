import IU13BMountTableWords
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Calculus
open HullCode
variable {f b c d t' I' T' : M.obj}

def two (M : ZFCModel.{0}) (x y : M.obj) :=
  M.pair (M.ordered (num M 0) x) (M.ordered (num M 1) y)

theorem two_inj (p : two M x y = two M a b) : x = a ∧ y = b := by
  have l : M.mem (M.ordered (num M 0) x) (two M x y) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have r : M.mem (M.ordered (num M 1) y) (two M x y) :=
    (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  change M.mem _ (two M x y) at l
  rw [p] at l r
  constructor
  · rcases (M.laws.pair_spec _ _ _).mp l with h|h
    · exact (ordered_inj (M := M) h).2
    exact (num_ne M (by decide : 0 ≠ 1) (ordered_inj (M := M) h).1).elim
  rcases (M.laws.pair_spec _ _ _).mp r with h|h
  · exact (num_ne M (by decide : 1 ≠ 0) (ordered_inj (M := M) h).1).elim
  exact (ordered_inj (M := M) h).2

theorem two_ne : two M x y ≠ M.empty := by
  have r : M.mem (M.ordered (num M 1) y) (two M x y) :=
    (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  exact fun e => M.laws.empty_spec _ (e ▸ r)

theorem two_map (u : M.mem x A) (v : M.mem y A) : M.Map (two M x y) (num M 2) A := by
  obtain ⟨s,m,e⟩ := constant (num M 2) u
  obtain ⟨t,h,a,b⟩ := change_at (a := num M 1) m v
  have zero := num_lt M (show 0 < 2 by decide)
  have one := num_lt M (show 1 < 2 by decide)
  have f := (a _ zero (num_ne M (by decide))).symm.trans (e _ zero)
  have z : t = two M x y := by
    apply M.laws.ext
    intro p
    rw [two,M.laws.pair_spec]
    constructor
    · intro pt
      obtain ⟨i,r,rfl⟩ := h.1 _ pt
      rcases (M.mem_succ (num M 1) i).mp r with hi|rfl
      · rcases (M.mem_succ (num M 0) i).mp hi with d|rfl
        · exact (M.laws.empty_spec _ d).elim
        exact .inl (by rw [f])
      exact .inr (by rw [b one])
    rintro (rfl|rfl)
    · exact f ▸ (h.2 _ zero).2
    exact b one ▸ (h.2 _ one).2
  exact z ▸ h

theorem empty_map (M : ZFCModel.{0}) (A : M.obj) : M.Map M.empty (num M 0) A :=
  ⟨fun _ a => (M.laws.empty_spec _ a).elim,fun _ a => (M.laws.empty_spec _ a).elim⟩

theorem two_mem (h : FiniteCore M P) (xp : M.mem x P) (yp : M.mem y P) :
    M.mem (two M x y) P :=
  h.words (fun _ i => i) (num_mem M 2) (two_map xp yp)
end Calculus
end IU13B1.Neeman
