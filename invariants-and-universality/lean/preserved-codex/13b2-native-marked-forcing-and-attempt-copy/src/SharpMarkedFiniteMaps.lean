import SharpMarkedFiniteSets
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Par : V.obj}

theorem sharp_marked_ordered {x y : V.obj} (xc : sharpLiteralConstructible V Par x)
    (yc : sharpLiteralConstructible V Par y) : sharpLiteralConstructible V Par (V.ordered x y) :=
  sharp_marked_pair (sharp_marked_pair xc xc) (sharp_marked_pair xc yc)

theorem sharp_marked_internal_finite_maps (V : ZFCModel.{0}) (Par U : V.obj) :
    ∀ n, V.mem n V.omega → ∀ f, V.Map f n U →
      (∀ i y, V.atPair f i y → sharpLiteralConstructible V Par y) →
      sharpLiteralConstructible V Par f := by
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V Par
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par :=
    funext fun x => funext fun y => propext (compat x y)
  have ce : sharpPackedConstructible V p = sharpLiteralConstructible V Par := by
    funext x
    apply propext
    unfold sharpPackedConstructible sharpLiteralConstructible
    rw [same]
  have dd : V.D (fun s => ∃ f, V.Map f (s 0) (s 1) ∧
      (∀ i y, V.atPair f i y → sharpPackedConstructible V (s 2) y) ∧
      ¬ sharpPackedConstructible V (s 2) f) := by
    apply D.some
    apply D.both (D.graph V 0 1 2)
    apply D.both
    · exact D.every (D.every ((D.atPair V 2 1 0).imp
        (sharp_packed_constructible_definable V 5 0)))
    · exact (sharp_packed_constructible_definable V 3 0).neg
  obtain ⟨B,rb⟩ := V.cut V.omega (push U (V.env p))
    (fun s => ∃ f, V.Map f (s 0) (s 1) ∧
      (∀ i y, V.atPair f i y → sharpPackedConstructible V (s 2) y) ∧
      ¬ sharpPackedConstructible V (s 2) f) dd
  change ∀ n, V.mem n B ↔ V.mem n V.omega ∧
    ∃ f, V.Map f n U ∧ (∀ i y, V.atPair f i y → sharpPackedConstructible V p y) ∧
      ¬ sharpPackedConstructible V p f at rb
  rw [ce] at rb
  intro n nr f fm fc
  by_contra fail
  obtain ⟨k,kB,min⟩ := V.laws.foundation B (nonempty_set ((rb _).mpr ⟨nr,f,fm,fc,fail⟩))
  obtain ⟨kr,F,mF,fC,fBad⟩ := (rb k).mp kB
  have each (j : V.obj) (jk : V.mem j k) (G : V.obj) (gJ : V.Map G j U)
      (gc : ∀ i y, V.atPair G i y → sharpLiteralConstructible V Par y) :
      sharpLiteralConstructible V Par G := Classical.byContradiction fun no =>
    min _ jk ((rb _).mpr ⟨V.omega_ord.1 _ kr _ jk,G,gJ,gc,no⟩)
  apply fBad
  rcases V.pred k kr with rfl|⟨j,jω,rfl⟩
  · have eq : F = V.empty := V.laws.ext _ _ fun z =>
      ⟨fun zF => (mF.1 _ zF).elim (fun i h => ((V.laws.empty_spec i h.1).elim)),
        fun h => (V.laws.empty_spec _ h).elim⟩
    exact eq.symm ▸ (SharpMarkedDomain.empty V Par).property
  · have jS := (V.mem_succ j j).mpr (.inr rfl)
    have lift (i : V.obj) (hi : V.mem i j) : V.mem i (V.succ j) :=
      (V.mem_succ _ _).mpr (.inl hi)
    obtain ⟨G,gR⟩ := V.relate j U (V.env F) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
    change V.Rel j U G (fun i y => V.atPair F i y) at gR
    obtain ⟨gm,read⟩ := gR.map (fun i ij =>
      ⟨_,(mF.2 _ (lift _ ij)).1,(mF.2 _ (lift _ ij)).2,fun y _ h => (map_at mF h).symm⟩)
    have sub (i y : V.obj) (h : V.atPair G i y) : V.atPair F i y :=
      (gR.2 _ _ (pair_domain gm h).1 (pair_domain gm h).2).mp h
    have gc := each j jS G gm (fun i y h => fC _ _ (sub _ _ h))
    have jc := sharp_literal_constructible_all_ordinals V Par (ord_mem V.omega_ord jω)
    let last := V.ordered j (V.app F j)
    have lc : sharpLiteralConstructible V Par last := sharp_marked_ordered jc (fC _ _ (mF.2 _ jS).2)
    have eq : F = V.sUnion (V.pair G (V.singleton last)) := V.laws.ext _ _ fun z => by
      rw [V.laws.union_spec]
      constructor
      · intro h
        obtain ⟨i,iS,rfl⟩ := mF.1 _ h
        rcases (V.mem_succ _ _).mp iS with ij|rfl
        · have v := map_at mF (read i ij)
          exact ⟨G,(V.laws.pair_spec _ _ _).mpr (.inl rfl),v.symm ▸ (gm.2 _ ij).2⟩
        · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
      · rintro ⟨A,a,h⟩
        rcases (V.laws.pair_spec _ _ _).mp a with rfl|rfl
        · obtain ⟨i,_,rfl⟩ := gm.1 _ h
          exact sub _ _ h
        · have e := ((V.laws.pair_spec _ _ _).mp h).elim id id
          exact e.symm ▸ (mF.2 _ jS).2
    exact eq.symm ▸ sharp_marked_insert gc lc

end IU13B2.Dyadic.InternalTree.Loom
