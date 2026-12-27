import IsometricCompression1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {n m k' S A H f U : M.obj}

theorem eventually_max (hn : M.mem n M.omega) (hm : M.mem m M.omega) :
    ∃ k, M.mem k M.omega ∧ M.mem n k ∧ M.mem m k := by
  rcases M.omega_ord.2.2 _ _ hn hm with rfl|l|l
  · have i := (M.mem_succ _ _).mpr (.inr (rfl : n = n))
    exact ⟨_,M.laws.infinity.1.2 _ hn,i,i⟩
  · exact ⟨_,M.laws.infinity.1.2 _ hm,(M.mem_succ _ _).mpr (.inl l),
      (M.mem_succ _ _).mpr (.inr rfl)⟩
  · exact ⟨_,M.laws.infinity.1.2 _ hn,(M.mem_succ _ _).mpr (.inr rfl),
      (M.mem_succ _ _).mpr (.inl l)⟩

theorem omega_bound (fin : FiniteSet M S) (sub : M.sub S A) (v : M.Map f A M.omega) :
    ∃ i, M.mem i M.omega ∧ ∀ x, M.mem x S → M.mem (M.app f x) i := by
  obtain ⟨L,l⟩ := M.relate S M.omega (M.env f)
    (fun s => ∃ n, M.atPair (s 2) (s 0) n ∧ M.mem n (s 1)) (by sets16410)
  change M.Rel S M.omega L (fun x i => ∃ n, M.atPair f x n ∧ M.mem n i) at l
  obtain ⟨i,hi,d⟩ := finite_tests fin l ⟨_,M.laws.infinity.1.1⟩ (by
    intro x j hx hj
    obtain ⟨i,hi,u,w⟩ := eventually_max (v.2 _ (sub _ hx)).1 hj
    refine ⟨i,hi,⟨_,(v.2 _ (sub _ hx)).2,u⟩,?_⟩
    rintro y _ ⟨n,t,r⟩
    exact ⟨n,t,M.omega_ord.2.1 _ hi _ w _ r⟩)
  refine ⟨i,hi,?_⟩
  intro x hx
  obtain ⟨_,p,t⟩ := d _ hx
  rw [map_at v p]
  exact t

structure FreeOmega (M : ZFCModel.{0}) (U : M.obj) : Prop where
  ultra : MaxFIP M M.omega U
  tails : ∀ n, M.mem n M.omega → Large M U (fun i => M.mem n i)

theorem free_omega (M : ZFCModel.{0}) : ∃ U, FreeOmega M U := by
  obtain ⟨L,l⟩ := M.cut (M.power M.omega) (M.env M.omega)
    (fun s => ∃ n, M.mem n (s 1) ∧ ∀ i, M.mem i (s 0) ↔ M.mem i (s 1) ∧ M.mem n i)
    (by sets16410)
  change ∀ T, M.mem T L ↔ M.mem T (M.power M.omega) ∧
    ∃ n, M.mem n M.omega ∧ ∀ i, M.mem i T ↔ M.mem i M.omega ∧ M.mem n i at l
  have s : M.sub L (M.power M.omega) := fun _ h => ((l _).mp h).1
  obtain ⟨P,p⟩ := M.relate L M.omega (M.env M.omega)
    (fun u => ∀ i, M.mem i (u 0) ↔ M.mem i (u 2) ∧ M.mem (u 1) i) (by sets16410)
  change M.Rel L M.omega P (fun T n => ∀ i, M.mem i T ↔ M.mem i M.omega ∧ M.mem n i) at p
  obtain ⟨f,m,d⟩ := ZFCModel.select p (fun _ h => ((l _).mp h).2)
  obtain ⟨U,u,h⟩ := maximal_fip s (by
    intro B t fin
    obtain ⟨i,hi,k⟩ := omega_bound fin t m
    exact ⟨i,hi,fun _ a => (d _ (t _ a) _).mpr ⟨hi,k _ a⟩⟩)
  refine ⟨U,h,?_⟩
  intro n hn
  obtain ⟨T,t⟩ := M.cut M.omega (M.env n) (fun a => M.mem (a 1) (a 0)) (by sets16410)
  exact ⟨T,u _ ((l _).mpr ⟨(M.laws.power_spec _ _).mpr (fun _ a => ((t _).mp a).1),
    n,hn,t⟩),fun _ a => ((t _).mp a).2⟩

end IU1796.History
