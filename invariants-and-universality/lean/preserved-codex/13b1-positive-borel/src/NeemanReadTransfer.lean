import NeemanSlice

/-! Transport the bounded issuer chart to *all* target representatives,
rather than just the ground labels in the range of the issuer arrow. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom IU13B2.Dyadic.InternalTree.Loom.RankSets
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X Y σ I F U B : M.obj}

def BinaryRecord (M : ZFCModel.{0}) (F I : M.obj) :=
  ∀ f g S a b x y C, ShortBinaryTest M f g S false →
    M.atPair I (M.ordered f a) x → M.atPair I (M.ordered g b) y → M.atPair F S C →
    (M.mem (M.ordered a b) C ↔ M.mem x y)

private def RecordIn (M : ZFCModel.{0}) (X F I : M.obj) :=
  ∀ f, M.mem f X → ∀ g, M.mem g X → ∀ S, M.mem S X → BinaryTestIn M X f g S false →
    ∀ a, M.mem a X → ∀ b, M.mem b X → ∀ p, M.mem p X → ∀ q, M.mem q X →
    OrderedIn M X p f a → OrderedIn M X q g b →
    ∀ x, M.mem x X → ∀ y, M.mem y X → ∀ C, M.mem C X →
    graphIn M X I p x → graphIn M X I q y → graphIn M X F S C →
    (graphIn M X C a b ↔ M.mem x y)

private theorem record_adm (M : ZFCModel.{0}) :
    Adm M (fun X v => RecordIn M X (v 3) (v 4)) := by
  have a := graphIn_adm_wide M 12 4 7 9 (by decide) (by decide) (by decide)
  have b := graphIn_adm_wide M 12 4 8 10 (by decide) (by decide) (by decide)
  have c := graphIn_adm_wide M 12 3 2 11 (by decide) (by decide) (by decide)
  have d := graphIn_adm_wide M 12 11 5 6 (by decide) (by decide) (by decide)
  have last := (((a.imp (b.imp (c.imp (d.iff (member M 9 10))))).all 11).all 10).all 9
  have u := ordered_test M 7 0 5 (by decide) (by decide) (by decide)
  have v := ordered_test M 8 1 6 (by decide) (by decide) (by decide)
  have section' := ((((u.imp (v.imp last)).all 8).all 7).all 6).all 5
  exact ((((binary_test_in_adm M false).imp section').all 2).all 1).all 0

private theorem record_iff (h : FiniteCore M X) (fx : M.mem F X) (ix : M.mem I X) :
    RecordIn M X F I ↔ BinaryRecord M F I := by
  have pair : ∀ i k, M.mem i X → M.mem k X → M.mem (M.ordered i k) X :=
    fun _ _ => h.ordered
  constructor
  · intro w f g S a b x y C t p q c
    have pX := key_mem h.trans ix p
    have qX := key_mem h.trans ix q
    have fX := key_mem h.trans (h.pair pX pX) (show M.atPair (M.singleton (M.ordered f a)) f a from
      (M.laws.pair_spec _ _ _).mpr (.inl rfl))
    have ax := edge_mem h.trans (h.pair pX pX) (show M.atPair (M.singleton (M.ordered f a)) f a from
      (M.laws.pair_spec _ _ _).mpr (.inl rfl))
    have gX := key_mem h.trans (h.pair qX qX) (show M.atPair (M.singleton (M.ordered g b)) g b from
      (M.laws.pair_spec _ _ _).mpr (.inl rfl))
    have bx := edge_mem h.trans (h.pair qX qX) (show M.atPair (M.singleton (M.ordered g b)) g b from
      (M.laws.pair_spec _ _ _).mpr (.inl rfl))
    have sx := key_mem h.trans fx c
    have cx := edge_mem h.trans fx c
    have xx := edge_mem h.trans ix p
    have yx := edge_mem h.trans ix q
    exact (graphIn_iff h.trans cx ax bx).symm.trans (w _ fX _ gX _ sx
      ((binary_test_in_iff h.trans fX gX sx pair).mpr t) _ ax _ bx _ pX _ qX
      ((ordered_in_iff h.trans pX fX ax).mpr rfl) ((ordered_in_iff h.trans qX gX bx).mpr rfl)
      _ xx _ yx _ cx ((graphIn_iff h.trans ix pX xx).mpr p)
      ((graphIn_iff h.trans ix qX yx).mpr q) ((graphIn_iff h.trans fx sx cx).mpr c))
  intro w f fX g gX S sx t a ax b bx p px q qx u v x xx y yx C cx ip iq c
  obtain rfl := (ordered_in_iff h.trans px fX ax).mp u
  obtain rfl := (ordered_in_iff h.trans qx gX bx).mp v
  exact (graphIn_iff h.trans cx ax bx).trans (w _ _ _ _ _ _ _ _
    ((binary_test_in_iff h.trans fX gX sx pair).mp t)
    ((graphIn_iff h.trans ix px xx).mp ip) ((graphIn_iff h.trans ix qx yx).mp iq)
    ((graphIn_iff h.trans fx sx cx).mp c))

theorem record_transfer (el : Elementary M Y X σ) (hy : FiniteCore M Y)
    (tx : M.isTrans X) (fy : M.mem F Y) (iy : M.mem I Y) (r : BinaryRecord M F I) :
    BinaryRecord M (M.app σ F) (M.app σ I) := by
  let v := fun k : Nat => if k = 3 then F else I
  have u : ∀ k, k < 5 → M.mem (v k) Y := by
    intro k _
    unfold v
    split
    · exact fy
    exact iy
  have test := elementary_transfer_parameters el (record_adm M) 5 v iy u
  exact (record_iff (hy.up el tx) (el.1.2 _ fy).1 (el.1.2 _ iy).1).mp
    (test.mp ((record_iff hy fy iy).mpr r))

theorem map_onto_image (el : Elementary M Y X σ) (ty : M.isTrans Y)
    (tx : M.isTrans X) (uy : M.mem U Y) (by' : M.mem B Y) (iy : M.mem I Y)
    (m : M.Map I U B) (o : M.Onto I U B) :
    M.Map (M.app σ I) (M.app σ U) (M.app σ B) ∧ M.Onto (M.app σ I) (M.app σ U) (M.app σ B) := by
  have a := graphIn_adm M 2 4 3 (by decide) (by decide) (by decide)
  have t := el.transfer3 (((member M 3 1).imp (((member M 4 0).and a).some 4)).all 3) uy by' iy
  have n := elementary_literal_map_image el ty tx uy by' iy m
  refine ⟨n,fun y h => ?_⟩
  have yx := tx _ (el.1.2 _ by').1 _ h
  obtain ⟨p,px,r,k⟩ := t.mp (by
    intro b bY bB
    obtain ⟨p,pu,rfl⟩ := o b bB
    have py := ty _ uy _ pu
    exact ⟨p,py,pu,(graphIn_iff ty iy py bY).mpr (m.2 _ pu).2⟩) _ yx h
  exact ⟨p,r,map_at n ((graphIn_iff tx (el.1.2 _ iy).1 px yx).mp k)⟩

end IU13B1.Neeman
