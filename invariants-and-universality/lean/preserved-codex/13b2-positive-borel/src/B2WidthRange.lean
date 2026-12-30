import B2StagePattern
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

theorem advancing_widths (c : V.sub W V.omega) (z : ∃ i, V.mem i W)
    (step : ∀ i, V.mem i W → ∃ j, V.mem j W ∧ V.mem i j) :
    ∀ n, V.mem n V.omega → ∃ i, V.mem i W ∧ V.mem n i := by
  refine V.induct (V.env W) (fun s => ∃ i, V.mem i (s 1) ∧ V.mem (s 0) i)
    (by sets16410) ?_ ?_
  · obtain ⟨i,l⟩ := z
    obtain ⟨j,k,m⟩ := step _ l
    rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 (c _ l) with h|h|h
    · exact ⟨j,k,h.symm ▸ m⟩
    · exact ⟨i,l,h⟩
    exact (V.laws.empty_spec _ h).elim
  rintro n w ⟨i,l,r⟩
  obtain ⟨j,k,m⟩ := step _ l
  rcases V.omega_ord.2.2 _ _ (V.laws.infinity.1.2 _ w) (c _ l) with h|h|h
  · exact ⟨j,k,h.symm ▸ m⟩
  · exact ⟨i,l,h⟩
  have bad : V.mem i i := by
    rcases (V.mem_succ _ _).mp h with p|p
    · exact V.omega_ord.2.1 _ (c _ l) _ r _ p
    exact p.symm ▸ r
  have b : V.mem i (V.pair i i) := (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨v,a,t⟩ := V.laws.foundation _ (nonempty_set b)
  have eq : v = i := ((V.laws.pair_spec _ _ _).mp a).elim id id
  exact (t i (eq.symm ▸ bad) b).elim

theorem stagePattern.widths_cofinal (t : stagePattern V I J L π T R X W d)
    (p : copyGameRun V I J L π Q P G) :
    ∀ n, V.mem n V.omega → ∃ k, V.mem k V.omega ∧ V.mem (V.app P k) X ∧
      V.mem n (V.app d (V.app P k)) := by
  obtain ⟨Y,h⟩ := V.cut V.omega (push V.omega (push P (push X (V.env d))))
    (fun s => ∃ k i, V.mem k (s 1) ∧ V.atPair (s 2) k i ∧ V.mem i (s 3) ∧
      V.atPair (s 4) i (s 0)) (by sets16410)
  have hit : ∀ k, V.mem k V.omega → V.mem (V.app P k) X → V.mem (V.app d (V.app P k)) Y := by
    intro k l u
    have a := t.widths.2 _ (p.path.2 _ l).1
    exact (h _).mpr ⟨a.1,k,_,l,(p.path.2 _ l).2,u,a.2⟩
  have read : ∀ i, V.mem i Y → ∃ k, V.mem k V.omega ∧ V.mem (V.app P k) X ∧
      V.app d (V.app P k) = i := by
    intro i a
    obtain ⟨_,k,j,l,v,b,u⟩ := (h _).mp a
    obtain rfl := (map_at p.path v).symm
    exact ⟨k,l,b,map_at t.widths u⟩
  obtain ⟨k,l,v⟩ := t.reached p
  have step : ∀ i, V.mem i Y → ∃ j, V.mem j Y ∧ V.mem i j := by
    intro i q
    obtain ⟨n,w,u,rfl⟩ := read _ q
    have j := V.laws.infinity.1.2 _ w
    have e := p.legal _ _ j ((V.mem_succ _ _).mpr (.inr rfl))
    obtain ⟨o,b⟩ := t.above _ _ (p.path.2 _ w).1 (p.path.2 _ j).1 e u
    exact ⟨_,hit _ j o,b⟩
  intro n w
  obtain ⟨i,r,b⟩ := advancing_widths (fun a q => ((h a).mp q).1) ⟨_,hit _ l v⟩ step _ w
  obtain ⟨j,q,o,rfl⟩ := read _ r
  exact ⟨j,q,o,b⟩


end IU13B2.Dyadic.InternalTree.Loom
