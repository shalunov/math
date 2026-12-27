import IU11121RowsPlane
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem threshold_inside (cut : Cut V.toSets x) (ne : x ≠ V.empty) :
    ∃ M : N V, 0 < M ∧ V.mem (frac 1 M) x := by
  have hit : ∃ q, V.mem q x := by
    by_contra bad
    exact ne (V.laws.ext _ _ fun q => iff_of_false (fun h => bad ⟨_,h⟩) (V.laws.empty_spec q))
  obtain ⟨q,hq⟩ := hit
  obtain ⟨a,b,pa,pb,rfl⟩ := read_pos (cut.2.1 _ hq).1
  have pos := add_pos pb pb
  refine ⟨b+b,pos,cut.2.2 _ _ (positive N.one_pos pos) hq ((frac_lt pos pb).mpr ?_)⟩
  rw [one_mul]
  exact (plus_incr b pb).trans_le (by simpa using mul_le_mul_of_nonneg_right (ge_one pa) pos.le)

theorem gap_outside (pr : Probability V.toSets S c μ) (ma : V.mem a c)
    (ne : V.app μ a ≠ V.empty) :
    ∃ M : N V, 0 < M ∧ ∀ e, V.mem e c → IU11122.Small V μ e M.val →
      ∃ t, V.mem t c ∧ (∀ z, V.mem z S → (V.mem z t ↔ ¬ V.mem z a ∨ V.mem z e)) ∧
        ∃ α β : N V, 0 < α ∧ α < β ∧ ¬ V.mem (frac α β) (V.app μ t) := by
  obtain ⟨N₀,hn,hit⟩ := threshold_inside (pr.2.2.1 _ ma) ne
  refine ⟨N₀+N₀,add_pos hn hn,?_⟩
  intro e me sm
  obtain ⟨u,du⟩ := difference V.laws a e
  have mu := pr.1.2.2.1 _ _ _ ma me du
  have pos : V.app μ u ≠ V.empty := by
    intro emp
    have su : IU11122.Small V μ u (N₀+N₀).val := by
      unfold IU11122.Small
      rw [emp]
      exact V.laws.empty_spec _
    obtain ⟨w,mw,un⟩ := IU11122.prefix_event_pair pr.1 me mu
    have sub : V.sub a w := by
      intro z hz
      rw [un,du];tauto
    exact IU11122.small_lower pr ma mw sub (IU11122.small_cup pr me mu un hn sm su) hit
  obtain ⟨t,dt⟩ := difference V.laws S u
  have mt := pr.1.2.2.1 _ _ _ pr.1.2.1 mu dt
  refine ⟨t,mt,fun z mz => by rw [dt,du];tauto,?_⟩
  have sub := (V.laws.power_spec _ _).mp (pr.1.1 _ mu)
  have dis : Disjoint V.toSets t u := fun z m h => ((dt _).mp m).2 h
  have un : UnionOf V.toSets t u S := by
    intro z
    rw [dt]
    have := sub z
    tauto
  have hsum := pr.2.2.2.2.2.1 t u S mt mu dis un
  have lack : ∃ q, V.mem q (V.app μ S) ∧ ¬ V.mem q (V.app μ t) := by
    by_contra no
    have back : V.sub (V.app μ S) (V.app μ t) := by
      intro z hz
      by_contra bad
      exact no ⟨z,hz,bad⟩
    have eq := V.laws.ext _ _ (fun z => Iff.intro
      (IU11122.measure_mono pr mt pr.1.2.1 ((V.laws.power_spec _ _).mp (pr.1.1 _ mt)) z) (back z))
    exact pos (cancel_add (pr.2.2.1 _ mt) (pr.2.2.1 _ mu) (zero_cut V)
      (pr.2.2.1 _ pr.1.2.1) hsum (.inr (.inl ⟨rfl,eq⟩)))
  obtain ⟨q,mq,no⟩ := lack
  obtain ⟨pq,lt⟩ := (pr.2.2.2.2.1 _).mp mq
  obtain ⟨a,b,pa,pb,rfl⟩ := read_pos pq
  exact ⟨a,b,pa,by simpa using (frac_lt (A := a) (C := 1) pb N.one_pos).mp lt,no⟩

end
end IU11121.Spectra.FreshRows
