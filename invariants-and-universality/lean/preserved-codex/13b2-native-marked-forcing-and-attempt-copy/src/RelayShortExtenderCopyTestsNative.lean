import RelayShortDerivedMarkerNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

theorem nominal_elementary_ordered_image {X Y j a b : M.obj}
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (ax : M.mem a X) (bx : M.mem b X) (px : M.mem (M.ordered a b) X) :
    M.app j (M.ordered a b) = M.ordered (M.app j a) (M.app j b) := by
  have p := ((ordered_in_iff tx px ax bx).mpr rfl)
  have q := (el.transfer3 (ordered_test M 0 1 2 (by decide) (by decide) (by decide)) px ax bx).mp p
  exact (ordered_in_iff ty (el.1.2 _ px).1 (el.1.2 _ ax).1 (el.1.2 _ bx).1).mp q

theorem short_extender_read_unique_test {E P Q f g a c S : M.obj} {b : Bool}
    (em : M.Map E P Q) (sp : M.mem S P) (st : ShortBinaryTest M f g S b) :
    ShortExtenderRead M E (M.ordered f a) (M.ordered g c) b ↔
      M.mem (M.ordered a c) (M.app E S) := by
  constructor
  · rintro ⟨f',g',a',c',T,B,x,y,tt,tb,ab⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) x
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) y
    have eq : T = S := M.laws.ext _ _ (fun z => (tt z).trans (st z).symm)
    subst T
    exact (map_at em tb).symm ▸ ab
  · intro r
    exact ⟨f,g,a,c,S,_,rfl,rfl,st,(em.2 _ sp).2,r⟩

/-- The actual predecessor/issuer copy rule for short extender tests:
the predecessor map moves only the functions, and the issuing map
moves only the support labels and E itself. The equality/membership
test sets are derived and agree in the two sources. -/
theorem short_extender_copy_two_seed_tests
    {X X' Y Y' p q E D A κ f g F G S a b : M.obj} {t : Bool}
    (ep : Elementary M X X' p) (eq : Elementary M Y Y' q)
    (xx : M.isTrans X) (xx' : M.isTrans X') (yy : M.isTrans Y) (yy' : M.isTrans Y')
    (xp : ∀ i k, M.mem i X → M.mem k X → M.mem (M.ordered i k) X)
    (xp' : ∀ i k, M.mem i X' → M.mem k X' → M.mem (M.ordered i k) X')
    (fx : M.mem f X) (gx : M.mem g X)
    (ff : PartialFunctionOn M κ A f F) (gg : PartialFunctionOn M κ A g G)
    (prod : M.Product κ κ D) (em : M.Map E (M.power D) S)
    (ex : M.mem E Y) (dy : M.mem (M.power D) Y) (sy : M.mem S Y)
    (testStock : M.mem (M.power D) X)
    (agree : ∀ R, M.sub R D → M.app p R = M.app q R)
    (ay : M.mem a Y) (by' : M.mem b Y) (pairY : M.mem (M.ordered a b) Y) :
    ShortExtenderRead M E (M.ordered f a) (M.ordered g b) t ↔
    ShortExtenderRead M (M.app q E) (M.ordered (M.app p f) (M.app q a))
      (M.ordered (M.app p g) (M.app q b)) t := by
  obtain ⟨R,rd,rt⟩ := actual_short_binary_test prod ff gg t
  have rp := (M.laws.power_spec _ _).mpr rd
  have rx := xx _ testStock _ rp
  have ry := yy _ dy _ rp
  have bY := yy _ sy _ (em.2 _ rp).1
  have qem := elementary_literal_map_image eq yy yy' dy sy ex em
  have qr : M.mem (M.app q R) (M.app q (M.power D)) := (eq.mem_iff ry dy).mpr rp
  have rt' := elementary_copies_binary_test ep xx xx' fx gx rx xp xp' rt
  rw [agree _ rd] at rt'
  have epos := (graphIn_iff yy ex ry bY).mpr (em.2 _ rp).2
  have copyPos := (eq.transfer3 (graphIn_adm M 0 1 2 (by decide) (by decide) (by decide)) ex ry bY).mp epos
  have eg := (graphIn_iff yy' (eq.1.2 _ ex).1 (eq.1.2 _ ry).1 (eq.1.2 _ bY).1).mp copyPos
  have er := map_at qem eg
  rw [short_extender_read_unique_test em rp rt,short_extender_read_unique_test qem qr rt',
    er,← nominal_elementary_ordered_image eq yy yy' ay by' pairY]
  exact (eq.mem_iff pairY bY).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets
