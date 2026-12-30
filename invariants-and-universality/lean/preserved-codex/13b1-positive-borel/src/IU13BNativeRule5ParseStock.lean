import IU13BNativeRule5Parse

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}} {P Raw δ H : V.obj}

private theorem space_rank (d : Inaccessible V δ) (h : levels V δ H)
    {A B X : V.obj} (ar : V.mem A (V.app H δ)) (br : V.mem B (V.app H δ))
    (xm : ∀ f, V.mem f X ↔ V.Map f A B) : V.mem X (V.app H δ) := by
  obtain ⟨T,t⟩ := V.cartesian A B
  refine rank_subset_mem h (rank_power_mem d h (limit_rank_product_object d h ar br t)) ?_
  intro f fx
  have m := (xm _).mp fx
  apply (V.laws.power_spec _ _).mpr
  intro z zf
  obtain ⟨x,hx,rfl⟩ := m.1 _ zf
  exact (t _).mpr ⟨_,_,hx,(m.2 _ hx).1,rfl⟩

theorem parse_raw_rank (d : Inaccessible V δ) (h : levels V δ H)
    (sy : Frame.Syntax V P Raw) : V.mem Raw (V.app H δ) := by
  obtain ⟨E,em⟩ := V.map_space V.omega (V.power P)
  obtain ⟨K,km⟩ := V.map_space V.omega V.omega
  obtain ⟨G,g⟩ := V.cartesian E K
  obtain ⟨C,c⟩ := V.cartesian G V.omega
  have w := rank_omega_mem d h
  have er := space_rank d h w (parse_bounds d h sy).1 em
  have kr := space_rank d h w w km
  refine rank_subset_mem h (limit_rank_product_object d h (limit_rank_product_object d h er kr g) w c) ?_
  intro a ra
  obtain ⟨e,k,i,r,s,iw,rfl,_⟩ := (sy.2 _).mp ra
  exact (c _).mpr ⟨_,_,(g _).mpr ⟨_,_,(em _).mpr r,(km _).mpr s,rfl⟩,iw,rfl⟩

private def grammarAt (V : ZFCModel.{0}) (Ω Masks e : V.obj) :=
  (∀ tag i j k, V.mem tag Ω → Frame.edge V e tag i j → Frame.edge V e tag i k → j = k) ∧
  ∀ i, V.mem i Ω → ∃ m, V.mem m Masks ∧
    ∀ t, V.mem t Ω → ((∃ j, Frame.edge V e t i j) ↔ V.mem t m)

/-- Construct the literal ranked stock by separating the full
space of two decoder graphs and one root address. -/
theorem parse_raw_stock (V : ZFCModel.{0}) {P : V.obj}
    (prod : V.Product V.omega V.omega P) : ∃ Raw, Frame.Syntax V P Raw := by
  obtain ⟨E,em⟩ := V.map_space V.omega (V.power P)
  obtain ⟨K,km⟩ := V.map_space V.omega V.omega
  obtain ⟨G,g⟩ := V.cartesian E K
  obtain ⟨C,c⟩ := V.cartesian G V.omega
  obtain ⟨R,r⟩ := V.cut C
    (push E (push K (push V.omega (push (Frame.child V) (V.env (Frame.masks V))))))
    (fun s => ∃ e k i t, V.mem e (s 1) ∧ V.mem k (s 2) ∧ V.mem i (s 3) ∧
      t = V.ordered e k ∧ s 0 = V.ordered t i ∧ Frame.ranked V (s 4) e k ∧
      grammarAt V (s 3) (s 5) e)
    (by unfold grammarAt Frame.ranked Frame.edge; sets16410)
  refine ⟨R,prod,fun a => ?_⟩
  constructor
  · intro ar
    obtain ⟨_,e,k,i,t,ee,kk,iw,rfl,rfl,rank,gr⟩ := (r _).mp ar
    exact ⟨_,_,_,(em _).mp ee,(km _).mp kk,iw,rfl,rank,gr⟩
  · rintro ⟨e,k,i,x,y,iw,rfl,rank,gr⟩
    have ee := (em _).mpr x
    have kk := (km _).mpr y
    exact (r _).mpr ⟨(c _).mpr ⟨_,_,(g _).mpr ⟨_,_,ee,kk,rfl⟩,iw,rfl⟩,
      _,_,_,_,ee,kk,iw,rfl,rfl,rank,gr⟩

theorem parse_raw_unique {Q Other : V.obj}
    (a : Frame.Syntax V P Raw) (b : Frame.Syntax V Q Other) : Raw = Other := by
  have pq : P = Q := V.laws.ext _ _ fun x => (a.1 _).trans (b.1 _).symm
  subst Q
  exact V.laws.ext _ _ fun c => (a.2 _).trans (b.2 _).symm

end IU13B1.RankClock.Rule5.Scope
