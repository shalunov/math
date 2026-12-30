import B2CopyProjection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

theorem first_large_index (m : V.Map I V.omega V.omega) (h : V.InjOn I V.omega)
    (v : V.mem e V.omega) : ∃ n, V.mem n V.omega ∧ ¬V.mem (V.app I n) e ∧
      ∀ k, V.mem k n → V.mem (V.app I k) e := by
  classical
  obtain ⟨Y,u⟩ := V.cut V.omega (push I (V.env e))
    (fun s => ∃ j, V.atPair (s 1) (s 0) j ∧ ¬V.mem j (s 2)) (by sets16410)
  have z : ∀ n, V.mem n Y ↔ V.mem n V.omega ∧ ¬V.mem (V.app I n) e := by
    intro n
    refine (u n).trans ⟨?_,?_⟩
    · rintro ⟨w,x,r,p⟩
      exact ⟨w,(map_at m r).symm ▸ p⟩
    exact fun q => ⟨q.1,_,(m.2 _ q.1).2,q.2⟩
  have ne : Y ≠ V.empty := by
    intro f
    apply smaller V.omega_card v
    refine ⟨I,⟨m.1,?_⟩,h⟩
    intro i k
    refine ⟨?_,(m.2 _ k).2⟩
    by_contra d
    exact V.laws.empty_spec _ (f ▸ (z _).mpr ⟨k,d⟩)
  obtain ⟨n,j,b⟩ := V.laws.foundation _ ne
  obtain ⟨l,r⟩ := (z _).mp j
  refine ⟨n,l,r,?_⟩
  intro k p
  by_contra a
  exact b _ p ((z _).mpr ⟨V.omega_ord.1 _ l _ p,a⟩)

theorem earlier_successor (l : V.mem n V.omega) (p : V.mem i n) :
    ∃ k, V.mem k V.omega ∧ n = V.succ k ∧ (i = k ∨ V.mem i k) := by
  have h : ∀ n, V.mem n V.omega → n = V.empty ∨ ∃ k, V.mem k V.omega ∧ n = V.succ k := by
    exact V.induct (push V.empty (V.env V.omega))
      (fun s => s 0 = s 1 ∨ ∃ k, V.mem k (s 2) ∧ s 0 = V.succ k)
      (by sets16410) (.inl rfl) (fun k m _ => .inr ⟨k,m,rfl⟩)
  rcases h _ l with e|⟨k,w,rfl⟩
  · exact (V.laws.empty_spec _ (e ▸ p)).elim
  exact ⟨k,w,rfl,((V.mem_succ _ _).mp p).symm⟩

theorem least_move_hits (m : V.Map I V.omega V.omega) (h : V.InjOn I V.omega)
    (least : ∀ n, V.mem n V.omega → LeastLegal V R F (V.app P n) (V.app I n))
    (l : V.mem i V.omega) (v : V.mem e V.omega)
    (later : ∀ k, k = i ∨ V.mem k i → V.mem (V.app I k) e)
    (leg : ∀ k, V.mem k V.omega → (i = k ∨ V.mem i k) → V.mem (V.app I k) e →
      SeenLegal V R F (V.app P (V.succ k)) e) :
    ∃ n, V.mem n V.omega ∧ V.mem i n ∧ V.app I n = e := by
  obtain ⟨n,w,d,z⟩ := first_large_index m h v
  have p : V.mem i n := by
    rcases V.omega_ord.2.2 _ _ w l with a|a|a
    · exact (d (later n (.inl a))).elim
    · exact (d (later n (.inr a))).elim
    exact a
  obtain ⟨k,u,rfl,b⟩ := earlier_successor w p
  have a := leg k u b (z _ ((V.mem_succ _ _).mpr (.inr rfl)))
  refine ⟨_,w,p,?_⟩
  rcases V.omega_ord.2.2 _ _ (m.2 _ w).1 v with q|q|q
  · exact q
  · exact (d q).elim
  exact ((least _ w).2 e q a).elim


end IU13B2.Dyadic.InternalTree.Loom
