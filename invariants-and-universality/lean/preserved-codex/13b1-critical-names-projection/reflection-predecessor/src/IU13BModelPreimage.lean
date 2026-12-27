import IU13BModelBT

/-! Pulling Borel events back through a continuous map, using Separation
and internal selection for the countable union step. -/
namespace IU13B.ModelBT
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X t b g : M.obj}

theorem SigmaOn.empty (h : SigmaOn M X b) : M.mem M.empty b := by
  obtain ⟨F,hF,e⟩ := h.compl _ h.full
  have eq : F = M.empty := M.laws.ext _ _ fun x =>
    ⟨fun m => (((e x).mp m).2 ((e x).mp m).1).elim, fun m => (M.laws.empty_spec x m).elim⟩
  exact eq ▸ hF

theorem preimage_table (hg : M.Map g X X) :
    ∃ r, M.Rel (M.power X) (M.power X) r (fun V U => Pre M X g V U) := by
  obtain ⟨r,h⟩ := M.relate (M.power X) (M.power X) (push X (M.env g))
    (fun s => ∀ x, M.mem x (s 1) ↔ M.mem x (s 2) ∧
      ∃ y, M.atPair (s 3) x y ∧ M.mem y (s 0)) (by int16410)
  refine ⟨r,h.1,fun V U hv hu => (h.2 _ _ hv hu).trans ?_⟩
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  apply and_congr_right
  intro hx
  constructor
  · rintro ⟨y,a,m⟩
    rw [map_at hg a]
    exact m
  · exact fun m => ⟨_,(hg.2 _ hx).2,m⟩

theorem union_set {e s : M.obj} (he : M.Map e M.omega s)
    (hs : ∀ E, M.mem E s → M.sub E X) :
    ∃ U, M.sub U X ∧ UnionOf M e U := by
  obtain ⟨U,hU⟩ := M.cut X (push M.omega (M.env e))
    (fun a => ∃ i E, M.mem i (a 1) ∧ M.atPair (a 2) i E ∧ M.mem (a 0) E) (by int16410)
  refine ⟨U,fun x hx => ((hU _).mp hx).1,fun x => ?_⟩
  rw [hU]
  constructor
  · rintro ⟨_,i,E,hi,H,m⟩
    exact ⟨i,hi,(map_at he H).symm ▸ m⟩
  · rintro ⟨i,hi,m⟩
    exact ⟨hs _ (he.2 _ hi).1 _ m,i,_,hi,(he.2 _ hi).2,m⟩

theorem continuous_measurable (B : Generated M X t b) (h : Continuous M X t g) :
    Measurable M X b g := by
  obtain ⟨r,R⟩ := preimage_table h.1
  obtain ⟨s,H⟩ := M.cut (M.power X) (push b (M.env r))
    (fun a => ∃ U, M.mem U (a 1) ∧ M.atPair (a 2) (a 0) U) (by int16410)
  have hs (V) : M.mem V s ↔ M.sub V X ∧ ∃ U, M.mem U b ∧ Pre M X g V U := by
    rw [H,M.laws.power_spec]
    apply and_congr_right
    intro hV
    apply exists_congr
    intro U
    apply and_congr_right
    intro hU
    exact R.2 V U ((M.laws.power_spec _ _).mpr hV)
      ((M.laws.power_spec _ _).mpr (B.sigma.sets _ hU))
  have ht : M.sub t s := by
    intro V hv
    obtain ⟨U,hu,p⟩ := h.2 V hv
    exact (hs _).mpr ⟨B.sigma.sets _ (B.opens _ hv),U,B.opens _ hu,p⟩
  suffices S : SigmaOn M X s from
    ⟨h.1,fun V hv => ((hs V).mp (B.least _ S ht V hv)).2⟩
  have sub (E) (m : M.mem E s) := ((hs E).mp m).1
  refine ⟨sub,(hs X).mpr ⟨fun _ hx => hx,X,B.sigma.full,fun x =>
    ⟨fun hx => ⟨hx,(h.1.2 _ hx).1⟩,fun hx => hx.1⟩⟩,?_,?_⟩
  · intro V hv
    obtain ⟨U,hu,p⟩ := ((hs _).mp hv).2
    obtain ⟨W,hw,w⟩ := B.sigma.compl U hu
    obtain ⟨F,hF⟩ := M.cut X (M.env V) (fun a => ¬M.mem (a 0) (a 1)) (by int16410)
    refine ⟨F,(hs _).mpr ⟨fun x hx => ((hF x).mp hx).1,W,hw,fun x => ?_⟩,hF⟩
    rw [w,p,hF (M.app g x)]
    apply and_congr_right
    intro hx
    exact ⟨fun k => ⟨(h.1.2 _ hx).1,fun m => k ⟨hx,m⟩⟩,fun k m => k.2 m.2⟩
  · intro e he
    obtain ⟨q,hq⟩ := M.relate M.omega b (push e (M.env r))
      (fun a => ∃ V, M.atPair (a 2) (a 0) V ∧ M.atPair (a 3) V (a 1)) (by int16410)
    obtain ⟨f,hf,p⟩ := select hq (fun i hi => by
      obtain ⟨U,hu,m⟩ := ((H _).mp (he.2 i hi).1).2
      exact ⟨U,hu,_,(he.2 i hi).2,m⟩)
    have l (i) (hi : M.mem i M.omega) : Pre M X g (M.app e i) (M.app f i) := by
      obtain ⟨V,v,m⟩ := p i hi
      change M.atPair e i V at v
      rw [map_at he v]
      exact (R.2 _ _ ((M.laws.power_spec _ _).mpr (map_at he v ▸ sub _ (he.2 _ hi).1))
        ((M.laws.power_spec _ _).mpr (B.sigma.sets _ (hf.2 _ hi).1))).mp m
    obtain ⟨V,hv,v⟩ := union_set he sub
    obtain ⟨U,hu,u⟩ := B.sigma.union f hf
    refine ⟨V,(hs _).mpr ⟨hv,U,hu,fun x => ?_⟩,v⟩
    rw [u,v]
    constructor
    · rintro ⟨i,hi,m⟩
      have a := (l i hi x).mp m
      exact ⟨a.1,i,hi,a.2⟩
    · rintro ⟨hx,i,hi,m⟩
      exact ⟨i,hi,(l i hi x).mpr ⟨hx,m⟩⟩

end IU13B.ModelBT
