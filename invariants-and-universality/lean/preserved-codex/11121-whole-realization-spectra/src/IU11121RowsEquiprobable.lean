import IU11121RowsBitSplit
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


theorem cylinder_agree (px : FairProduct V.toSets k j x b μ)
    (py : FairProduct V.toSets k j x b ν)
    (fin : FiniteSubset V.toSets u j) (m : V.Map a u V.two) (h : Cylinder V.toSets x u a e) :
    V.app μ e = V.app ν e := by
  have alg : Algebra V j x b := ⟨px.2.1,px.2.2.1⟩
  have p := px.2.2.2.1
  have q := py.2.2.2.1
  obtain ⟨d,_,hd⟩ := agreement_family p q
  obtain ⟨B,hB⟩ := V.cut (V.power j) (push x (push V.two (V.env d)))
    (fun z => ∀ a e, V.Map a (z 0) (z 2) →
      (∀ r, V.mem r e ↔ V.mem r (z 1) ∧
        ∀ i, V.mem i (z 0) → ∃ w, V.atPair r i w ∧ V.atPair a i w) → V.mem e (z 3))
    (by sets16410)
  have read (t) : V.mem t B ↔ V.sub t j ∧
      ∀ a e, V.Map a t V.two → Cylinder V.toSets x t a e → V.mem e d := by
    refine (hB _).trans ((and_congr (V.laws.power_spec _ _) Iff.rfl).trans (and_congr_right fun sub => ?_))
    refine forall_congr' fun A => forall_congr' fun E => imp_congr_right fun mA =>
      imp_congr ?_ Iff.rfl
    refine forall_congr' fun r => iff_congr Iff.rfl (and_congr_right fun rx => ?_)
    have mr := (alg.1 _).mp rx
    refine forall_congr' fun i => imp_congr_right fun mi => ?_
    exact ⟨fun ⟨_,hr,ha⟩ => (map_at mr hr).trans (map_at mA ha).symm,fun eq =>
      ⟨_,(mr.2 _ (sub _ mi)).2,eq.symm ▸ (mA.2 _ mi).2⟩⟩
  have good : V.mem u B := by
    refine finite_induction B ?_ ?_ fin
    · refine (read _).mpr ⟨fun _ m => (V.laws.empty_spec _ m).elim,?_⟩
      intro A E _ ce
      have eq : E = x := V.laws.ext _ _ fun r => (ce r).trans
        ⟨And.left,fun z => ⟨z,fun _ m => (V.laws.empty_spec _ m).elim⟩⟩
      rw [eq]
      exact (hd _).mpr ⟨p.1.2.1,same_unit p.2.2.2.2.1 q.2.2.2.2.1⟩
    intro t i ft ij no ih
    have fn : FiniteSubset V.toSets (V.adjoin t i) j :=
      ⟨fun z mz => ((V.adjoin_iff _ _ _).mp mz).elim (ft.1 z) (fun eq => eq.symm ▸ ij),
        finite_adjoin (M := V) ft.2 no⟩
    refine (read _).mpr ⟨fn.1,?_⟩
    intro A E mA ce
    obtain ⟨C,mC,_⟩ := restrict_map mA (show V.sub t (V.adjoin t i) from
      fun j mj => (V.adjoin_iff _ _ _).mpr (.inl mj))
    obtain ⟨D,mD,cD,_⟩ := cylinder alg ft mC
    have eq := ((hd D).mp (((read _).mp ih).2 _ _ mC cD)).2
    obtain ⟨F,G,L,R,mF,mG,cF,cG,mL,mR,dis,un⟩ := split_bits alg ft ij no mC cD
    have l := p.2.2.2.2.2.1 _ _ _ mL mR dis un
    have r := q.2.2.2.2.2.1 _ _ _ mL mR dis un
    rw [px.2.2.2.2 _ _ _ _ _ fn mF mA cF ce,px.2.2.2.2 _ _ _ _ _ fn mG mA cG ce,eq] at l
    rw [py.2.2.2.2 _ _ _ _ _ fn mF mA cF ce,py.2.2.2.2 _ _ _ _ _ fn mG mA cG ce] at r
    have mE := alg.2.2.1 _ ⟨_,_,fn,mA,ce⟩
    exact (hd _).mpr ⟨mE,half_unique (p.2.2.1 _ mE) (q.2.2.1 _ mE) (q.2.2.1 _ mD) l r⟩
  exact ((hd _).mp (((read _).mp good).2 _ _ m h)).2

end
end IU11121.Spectra.FreshRows
