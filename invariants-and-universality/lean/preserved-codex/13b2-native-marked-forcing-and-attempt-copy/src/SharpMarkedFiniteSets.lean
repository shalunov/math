import SharpMarkedZF
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Par : V.obj}

theorem sharp_marked_insert {x y : V.obj}
    (xc : sharpLiteralConstructible V Par x) (yc : sharpLiteralConstructible V Par y) :
    sharpLiteralConstructible V Par (V.sUnion (V.pair x (V.singleton y))) :=
  sharp_marked_union (sharp_marked_pair xc (sharp_marked_pair yc yc))

theorem sharp_marked_ordinal_finite_subsets (V : ZFCModel.{0}) (Par : V.obj) :
    ∀ n, V.mem n V.omega → ∀ x, V.sub x n → sharpLiteralConstructible V Par x := by
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V Par
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V Par :=
    funext fun x => funext fun y => propext (compat x y)
  have ce : sharpPackedConstructible V p = sharpLiteralConstructible V Par := by
    funext x
    apply propext
    unfold sharpPackedConstructible sharpLiteralConstructible
    rw [same]
  have dd : V.D (fun s => ∃ x, V.sub x (s 0) ∧ ¬ sharpPackedConstructible V (s 1) x) := by
    apply D.some
    apply D.both
    · unfold Sets.sub
      exact D.every ((D.atom V 0 1).imp (D.atom V 0 2))
    · exact (sharp_packed_constructible_definable V 2 0).neg
  obtain ⟨B,rb⟩ := V.cut V.omega (V.env p)
    (fun s => ∃ x, V.sub x (s 0) ∧ ¬ sharpPackedConstructible V (s 1) x) dd
  change ∀ n, V.mem n B ↔ V.mem n V.omega ∧
    ∃ x, V.sub x n ∧ ¬ sharpPackedConstructible V p x at rb
  rw [ce] at rb
  intro n nr x sub
  by_contra fail
  obtain ⟨k,kB,min⟩ := V.laws.foundation B (nonempty_set ((rb _).mpr ⟨nr,x,sub,fail⟩))
  obtain ⟨kr,Y,yK,yBad⟩ := (rb k).mp kB
  have o := ord_mem V.omega_ord kr
  have each (j : V.obj) (jk : V.mem j k) (Z : V.obj) (zJ : V.sub Z j) :
      sharpLiteralConstructible V Par Z := Classical.byContradiction fun no =>
    min _ jk ((rb _).mpr ⟨V.omega_ord.1 _ kr _ jk,Z,zJ,no⟩)
  apply yBad
  rcases V.pred k kr with rfl|⟨j,jω,rfl⟩
  · have eq : Y = V.empty := V.laws.ext _ _ fun z =>
      ⟨yK z,fun h => (V.laws.empty_spec _ h).elim⟩
    exact eq.symm ▸ (SharpMarkedDomain.empty V Par).property
  · obtain ⟨Z,rZ⟩ := V.cut Y (V.env j) (fun s => V.mem (s 0) (s 1)) (D.atom V 0 1)
    change ∀ z, V.mem z Z ↔ V.mem z Y ∧ V.mem z j at rZ
    have jS := (V.mem_succ j j).mpr (.inr rfl)
    have Zc := each _ jS Z (fun z hz => ((rZ z).mp hz).2)
    have jc := sharp_literal_constructible_all_ordinals V Par (ord_mem o jS)
    by_cases jy : V.mem j Y
    · have eq : Y = V.sUnion (V.pair Z (V.singleton j)) := V.laws.ext _ _ fun z => by
        rw [V.laws.union_spec]
        constructor
        · intro zy
          rcases (V.mem_succ _ _).mp (yK _ zy) with l|e
          · exact ⟨Z,(V.laws.pair_spec _ _ _).mpr (.inl rfl),(rZ _).mpr ⟨zy,l⟩⟩
          · exact ⟨V.singleton j,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
              (V.laws.pair_spec _ _ _).mpr (.inl e)⟩
        · rintro ⟨L,li,zi⟩
          rcases (V.laws.pair_spec _ _ _).mp li with rfl|rfl
          · exact ((rZ _).mp zi).1
          · have eq := ((V.laws.pair_spec _ _ _).mp zi).elim id id
            exact eq.symm ▸ jy
      exact eq.symm ▸ sharp_marked_insert Zc jc
    · have eq : Y = Z := V.laws.ext _ _ fun z => by
        refine ⟨fun h => (rZ _).mpr ⟨h,?_⟩,fun h => ((rZ _).mp h).1⟩
        rcases (V.mem_succ _ _).mp (yK _ h) with e|rfl
        · exact e
        · exact (jy h).elim
      exact eq.symm ▸ Zc

theorem sharp_marked_contains_finite_ordinal_full_power (V : ZFCModel.{0}) (Par : V.obj)
    {n : V.obj} (hn : V.mem n V.omega) : sharpLiteralConstructible V Par (V.power n) := by
  have nc := sharp_literal_constructible_all_ordinals V Par (ord_mem V.omega_ord hn)
  obtain ⟨P,pc,hP⟩ := sharp_marked_internal_power nc
  have eq : P = V.power n := V.laws.ext _ _ fun y =>
    (hP y).trans ((and_iff_right_of_imp (sharp_marked_ordinal_finite_subsets V Par n hn y)).trans
      (V.laws.power_spec _ _).symm)
  exact eq ▸ pc

end IU13B2.Dyadic.InternalTree.Loom
