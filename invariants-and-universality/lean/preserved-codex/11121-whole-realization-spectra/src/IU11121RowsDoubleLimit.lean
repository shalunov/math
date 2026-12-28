import IU11121RowsBoundedLift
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


theorem double_sup {P : Amount V → Prop} {a x y : Amount V}
    (ne : ∃ z, P z) (read : ∀ q, V.mem q a.val → ∃ z, P z ∧ V.mem q z.val)
    (le : ∀ z, P z → x + (z+z) ≤ y) : x + (a+a) ≤ y := by
  rw [← add_assoc]
  apply add_sup ne read
  intro u pu
  rw [add_right_comm]
  apply add_sup ne read
  intro v pv
  rw [add_assoc]
  rcases le_total u v with h|h
  · exact (add_le_add_right (add_le_add_left h v) x).trans (le v pv)
  exact (add_le_add_right (add_le_add_right h u) x).trans (le u pu)

theorem smaller_amount (x : Amount V) (m : V.mem q x.val) :
    ∃ z : Amount V, z < x ∧ V.mem q z.val := by
  obtain ⟨pq,r,mr,qr⟩ := x.cut.2.1 _ m
  obtain ⟨a,b,_,hb,rfl⟩ := read_pos (x.cut.2.1 _ mr).1
  obtain ⟨d,wd⟩ := low_set a b
  let t : Amount V := ⟨d,weight_cut hb wd⟩
  refine ⟨t,lt_of_le_not_ge ?_ ?_,(wd _).mpr ⟨pq,qr⟩⟩
  · exact fun z h => x.cut.2.2 _ _ ((wd z).mp h).1 mr ((wd z).mp h).2
  exact fun l => lt_irrefl _ ((frac_lt hb hb).mp ((wd _).mp (l _ mr)).2)

def TwiceBound (V : ZFCModel.{0}) (b f μ : V.obj) :=
  ∀ a, V.mem a b → qty V f a ≤ qty V μ a + qty V μ a

theorem bounded_limit (pr : Probability V.toSets i b μ) (cf : ChargeE V b f)
    (dom : TwiceBound V b f μ) (mg : V.Map g V.omega b) (inc : Inc V.toSets g)
    (un : UnionSeq V.toSets g a) {z : Amount V}
    (bound : ∀ n, V.mem n V.omega → qty V f (V.app g n) ≤ z) : qty V f a ≤ z := by
  let P (u : Amount V) := ∃ n, V.mem n V.omega ∧ qty V μ (V.app g n) = u
  have cm := probability_charge pr
  have ma := pr.1.2.2.2 _ _ mg un
  have al := sigma_field pr.1
  have read (q) (m : V.mem q (qty V μ a).val) : ∃ u, P u ∧ V.mem q u.val := by
    rw [qty_val cm.1 ma] at m
    obtain ⟨n,mn,e⟩ := (pr.2.2.2.2.2.2 g a mg inc un q).mp m
    exact ⟨_,⟨n,mn,rfl⟩,by rw [qty_val cm.1 (mg.2 _ mn).1];exact e⟩
  apply le_of_add_le_add_right (a := qty V μ a + qty V μ a)
  apply double_sup (P := P) ⟨_,V.empty,V.laws.infinity.1.1,rfl⟩ read
  rintro _ ⟨n,mn,rfl⟩
  have m := (mg.2 _ mn).1
  have s : V.sub (V.app g n) a := fun _ h => (un _).mpr ⟨n,mn,h⟩
  have t := charge_part al cm ma m s
  rw [← charge_part al cf ma m s,← t]
  apply le_trans (add_le_add_left (add_le_add (bound _ mn) (dom _ (inO al ma m))) _)
  exact le_of_eq (by ac_rfl)

theorem bounded_continuous (pr : Probability V.toSets i b μ) (cf : ChargeE V b f)
    (dom : TwiceBound V b f μ) (mg : V.Map g V.omega b) (inc : Inc V.toSets g)
    (un : UnionSeq V.toSets g a) (q) :
    V.mem q (V.app f a) ↔ ∃ n, V.mem n V.omega ∧ V.mem q (V.app f (V.app g n)) := by
  have ma := pr.1.2.2.2 _ _ mg un
  constructor
  · intro hit
    rw [← qty_val cf.1 ma] at hit
    obtain ⟨z,lt,m⟩ := smaller_amount _ hit
    by_contra bad
    apply lt.not_ge
    apply bounded_limit pr cf dom mg inc un
    intro n mn
    apply le_of_not_ge
    intro le
    exact bad ⟨n,mn,by rw [← qty_val cf.1 (mg.2 _ mn).1];exact le q m⟩
  rintro ⟨n,mn,m⟩
  rw [← qty_val cf.1 (mg.2 _ mn).1] at m
  rw [← qty_val cf.1 ma]
  exact charge_le (sigma_field pr.1) cf ma (mg.2 _ mn).1
    (fun z h => (un z).mpr ⟨_,mn,h⟩) _ m

end
end IU11121.Spectra.FreshRows
