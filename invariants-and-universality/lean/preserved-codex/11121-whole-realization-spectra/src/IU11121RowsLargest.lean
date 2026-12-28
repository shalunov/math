import IU11121RowsPointSup
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem upper_part_law (sd : Sigma V.toSets p d) (ed : V.sub e d)
    (all : ∀ g, V.mem g L → PartLaw V i d e ρ F g)
    (line : ChargeLine V d L) (up : UpperGraph V d L f) : PartLaw V i d e ρ F f := by
  refine ⟨⟨up.1,?_⟩,?_,?_,?_⟩
  · intro a u t ma mu dis un
    have mt := sigma_cup sd ma mu un
    apply le_antisymm
    · by_cases ne : ∃ g, V.mem g L
      · apply upper_plus up mu ne
        intro g mg
        rw [add_comm]
        apply upper_plus up ma ne
        intro h mh
        rw [add_comm]
        rcases line _ _ mg mh with l|l
        · exact (add_le_add_right (l _ mu) _).trans
            (((all h mh).1.2 _ _ _ ma mu dis un).le.trans (up.2.1 h mh t mt))
        exact (add_le_add_left (l _ ma) _).trans
          (((all g mg).1.2 _ _ _ ma mu dis un).le.trans (up.2.1 g mg t mt))
      have z (x) (m : V.mem x d) : qty V f x ≤ 0 := upper_le up m fun _ h => (ne ⟨_,h⟩).elim
      exact (add_le_add (z a ma) (z u mu)).trans ((add_zero _).le.trans (amount_nonneg _))
    apply upper_le up mt
    intro g mg
    rw [← (all _ mg).1.2 a u t ma mu dis un]
    exact add_le_add (up.2.1 _ mg _ ma) (up.2.1 _ mg _ mu)
  · intro s a ms inc un q hit
    have ma := sd.2.2.2 _ _ ms un
    rw [← qty_val up.1 ma] at hit
    obtain ⟨g,mg,m⟩ := up.2.2 _ _ ma hit
    have k := all g mg
    rw [qty_val k.1.1 ma] at m
    obtain ⟨n,mn,h⟩ := k.2.1 _ _ ms inc un _ m
    have t := (ms.2 _ mn).1
    rw [← qty_val k.1.1 t] at h
    exact ⟨_,mn,by rw [← qty_val up.1 t];exact up.2.1 _ mg _ t q h⟩
  · exact fun _ m => upper_le up (ed _ m) fun _ mg => (all _ mg).2.2.1 _ m
  exact fun _ m no => le_antisymm
    (upper_le up m fun _ mg => ((all _ mg).2.2.2 _ m no).le) (amount_nonneg _)

theorem largest_part_law (sd : Sigma V.toSets p d) (se : Sigma V.toSets p e) (ed : V.sub e d)
    (cρ : ChargeE V d ρ) (mf : V.Map F i i) :
    ∃ f, PartLaw V i d e ρ F f ∧
      ∀ g, PartLaw V i d e ρ F g → BelowE V d f g → BelowE V d g f := by
  obtain ⟨H,hH⟩ := part_bank sd ed cρ mf
  obtain ⟨L,sL,line,top⟩ := longest_line (H := H) fun _ m => ((hH _).mp m).1
  have all := fun g mg => (hH g).mp (sL g mg)
  obtain ⟨f,up⟩ := point_sup sd se.2.1 all
  refine ⟨f,upper_part_law sd ed all line up,?_⟩
  intro g pg le
  have m := top g ((hH _).mpr pg) (fun x mx a ma => (up.2.1 x mx a ma).trans (le a ma))
  exact up.2.1 _ m

theorem continuous_charge_add (cf : ChargeE V d f) (cg : ChargeE V d g) (ch : ChargeE V d h)
    (ctf : ContinuousFromBelow V d f) (ctg : ContinuousFromBelow V d g)
    (tot : TotalE V d f g h) (sig : Sigma V.toSets p d) : ContinuousFromBelow V d h := by
  intro s a ms inc un q mem
  have ma := sig.2.2.2 _ _ ms un
  rw [← qty_val ch.1 ma,← tot _ ma] at mem
  obtain ⟨Q,_,rq,_,_⟩ := IU11122.ratio_codes V
  have mq := (rq q).mpr (((qty V f a + qty V g a).cut.2.1 _ mem).1)
  obtain ⟨α,β,ap,bp,rfl⟩ := read_pos ((rq _).mp mq)
  obtain ⟨w,wt⟩ := low_set α β
  let z : Amount V := ⟨_,weight_cut bp wt⟩
  by_contra bad
  have no (n) (mn : V.mem n V.omega) : qty V h (V.app s n) ≤ z := by
    have nope : ¬ V.mem (frac α β) (qty V h (V.app s n)).val :=
      fun l => bad ⟨_,mn,by rw [← qty_val ch.1 (ms.2 _ mn).1];exact l⟩
    exact ProductSpace.omitted (qty V h (V.app s n)).cut bp nope ap wt
  have step (u) (cu : ChargeE V d u) (ct : ContinuousFromBelow V d u) (x : Amount V)
      (le : ∀ n, V.mem n V.omega → x + qty V u (V.app s n) ≤ z) :
      x + qty V u a ≤ z := by
    apply add_sup (P := fun t => ∃ n, V.mem n V.omega ∧ qty V u (V.app s n) = t)
      ⟨_,_,V.laws.infinity.1.1,rfl⟩
    · intro q m
      rw [qty_val cu.1 ma] at m
      obtain ⟨n,mn,h'⟩ := ct _ _ ms inc un _ m
      exact ⟨_,⟨n,mn,rfl⟩,by rw [qty_val cu.1 (ms.2 _ mn).1];exact h'⟩
    rintro _ ⟨n,mn,rfl⟩
    exact le n mn
  have l : qty V f a + qty V g a ≤ z := by
    apply step g cg ctg
    intro n mn
    rw [add_comm]
    apply step f cf ctf
    intro j mj
    rw [add_comm]
    have x := (ms.2 _ mj).1
    have y := (ms.2 _ mn).1
    rcases V.omega_ord.2.2 _ _ mj mn with eq|lt|gt
    · rw [eq,tot _ y]; exact no _ mn
    · exact (add_le_add_left (charge_le (sigma_field sig) cf y x (inc_all ms inc mn lt)) _).trans
        ((tot _ y).le.trans (no _ mn))
    exact (add_le_add_right (charge_le (sigma_field sig) cg x y (inc_all ms inc mj gt)) _).trans
      ((tot _ x).le.trans (no _ mj))
  exact lt_irrefl _ ((frac_lt bp bp).mp ((wt _).mp (l _ mem)).2)

end
end IU11121.Spectra.FreshRows
