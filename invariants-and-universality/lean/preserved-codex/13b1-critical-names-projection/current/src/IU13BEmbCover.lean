import IU13BEmbPairs

/-! Every member of a level is a subset of an earlier level.
Transfer the bounded statement about the restriction of the hierarchy.
We quantify over all potential values of an edge. In the target we
will use the particular image of an actual ground edge. -/
namespace IU13B1.Large.Emb
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X Y j F a W b w z : M.obj}

def IsPair (M : ZFCModel.{u}) (Z u v p : M.obj) :=
  ∀ t, M.mem t Z → (M.mem t p ↔ t = u ∨ t = v)

theorem isPair_iff (tx : M.isTrans X) {u v p : M.obj}
    (hu : M.mem u X) (hv : M.mem v X) (hp : M.mem p X) :
    IsPair M X u v p ↔ p = M.pair u v := by
  constructor
  · intro e
    apply M.laws.ext
    intro t
    rw [M.laws.pair_spec]
    constructor
    · exact fun h => (e _ (tx _ hp _ h)).mp h
    · rintro (rfl|rfl)
      · exact (e _ hu).mpr (.inl rfl)
      · exact (e _ hv).mpr (.inr rfl)
  · rintro rfl t _
    exact M.laws.pair_spec _ _ _

def Link (M : ZFCModel.{u}) (Z F b w : M.obj) :=
  ∃ p, M.mem p Z ∧ ∃ u, M.mem u Z ∧ ∃ v, M.mem v Z ∧
    M.mem p F ∧ IsPair M Z b b u ∧ IsPair M Z b w v ∧ IsPair M Z u v p

theorem link_iff (tx : M.isTrans X) (hf : M.mem F X)
    (hb : M.mem b X) (hw : M.mem w X) : Link M X F b w ↔ M.atPair F b w := by
  constructor
  · rintro ⟨p,hp,u,hu,v,hv,t,l,r,e⟩
    rw [(isPair_iff tx hu hv hp).mp e,(isPair_iff tx hb hb hu).mp l,
      (isPair_iff tx hb hw hv).mp r] at t
    exact t
  · intro t
    have p := tx _ hf _ t
    refine ⟨_,p,M.pair b b,tx _ p _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
      M.pair b w,tx _ p _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),t,?_,?_,?_⟩ <;>
      exact fun _ _ => M.laws.pair_spec _ _ _

def Covers (M : ZFCModel.{u}) (Z W a F : M.obj) :=
  ∀ z, M.mem z Z → M.mem z W → ∃ b, M.mem b Z ∧ M.mem b a ∧
    ∀ w, M.mem w Z → Link M Z F b w → ∀ t, M.mem t Z → M.mem t z → M.mem t w

theorem dLink (M : ZFCModel.{u}) :
    Adm M (fun Z v => Link M Z (v 2) (v 4) (v 5)) := by
  have l := ((member M 9 7).iff ((equal M 9 4).or (equal M 9 4))).all 9
  have r := ((member M 9 8).iff ((equal M 9 4).or (equal M 9 5))).all 9
  have e := ((member M 9 6).iff ((equal M 9 7).or (equal M 9 8))).all 9
  exact ((((member M 6 2).and (l.and (r.and e))).some 8).some 7).some 6

theorem dCovers (M : ZFCModel.{u}) :
    Adm M (fun Z v => Covers M Z (v 0) (v 1) (v 2)) := by
  have sub := ((member M 6 3).imp (member M 6 5)).all 6
  have test := ((dLink M).imp sub).all 5
  exact ((member M 3 0).imp (((member M 4 1).and test).some 4)).all 3

theorem lift_cover (h : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (hW : M.mem W X) (ha : M.mem a X) (hf : M.mem F X)
    (fix : M.app j a = a) (low : ∀ i, M.mem i a → M.app j i = i)
    (cover : ∀ u, M.mem u W → ∃ i, M.mem i a ∧ ∀ v, M.atPair F i v → M.sub u v)
    (hz : M.mem z (M.app j W)) :
    ∃ i, M.mem i a ∧ ∀ v, M.atPair F i v → M.sub z (M.app j v) := by
  have prop : Covers M X W a F := by
    intro u _ m
    obtain ⟨i,l,q⟩ := cover u m
    have t := tx _ ha _ l
    exact ⟨_,t,l,fun v hv k w _ => q v ((link_iff tx hf t hv).mp k) w⟩
  have t : Covers M Y (M.app j W) (M.app j a) (M.app j F) :=
    (h.transfer3 (dCovers M) hW ha hf).mp prop
  rw [fix] at t
  have zy := ty _ (h.1.2 _ hW).1 _ hz
  obtain ⟨i,iy,ia,l⟩ := t z zy hz
  refine ⟨i,ia,fun v k u m => ?_⟩
  have e := h.atPair tx ty hf k
  rw [low i ia] at e
  have p := ty _ (h.1.2 _ hf).1 _ e
  have r := ty _ p (M.pair i (M.app j v)) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  have vy := ty _ r (M.app j v) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact l _ vy ((link_iff ty (h.1.2 _ hf).1 iy vy).mpr e) u (ty _ zy _ m) m

end IU13B1.Large.Emb
