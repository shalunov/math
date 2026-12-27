import IU11121RowsFiniteBits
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


theorem carry_weight (R : RandomOver V W k) (h : Weight α β x) :
    Weight (num R α) (num R β) (R.old x) := by
  intro t
  change W.mem t (R.old x) ↔ PosRat W.toSets t ∧ RatLT W.toSets t (W.ordered (R.old α.val) (R.old β.val))
  rw [← lift_ordered R]
  constructor
  · intro mt
    obtain ⟨q,mq,rfl⟩ := (R.membership _ _).mp mt
    obtain ⟨p,lt⟩ := (h _).mp mq
    exact ⟨(old_positive R _).mpr p,(old_rat_lt R _ _).mpr lt⟩
  rintro ⟨p,lt⟩
  obtain ⟨q,pq,rfl⟩ := positive_old R p
  exact (lift_mem R _ _).mpr ((h q).mpr ⟨pq,(old_rat_lt R _ _).mp lt⟩)

variable {x' b' c' f' g' r' d' a' : W.obj}

theorem cylinder_mass (R : RandomOver V W k) (P : Data V V.omega x b c f g)
    (P' : Data W W.omega x' b' c' f' g') (mn : V.mem n V.omega)
    (ma : V.Map a n V.two) (ma' : W.Map a' (R.old n) W.two)
    (cy : Cylinder V.toSets x n a d) (cy' : Cylinder W.toSets x' (R.old n) a' d') :
    R.old (V.app g d) = W.app g' d' := by
  obtain ⟨s,sp⟩ := V.map_space n V.two
  obtain ⟨hc,wt,_⟩ := cylinder_value P.alg.1 P.led (omega_init mn) ma cy sp
  have sp' := old_patterns R mn sp
  obtain ⟨hc',wt',_⟩ := cylinder_value P'.alg.1 P'.led (omega_init ((old_nat R _).mpr mn)) ma' cy' sp'
  rw [P.same hc,P'.same hc']
  have fs := finite_space (finite_num V mn) sp
  have num_eq : number W (R.old s) = num R (number V s) :=
    N.ext (count_eq_num (finite_space (finite_num W ((old_nat R _).mpr mn)) sp')
      ((old_nat R _).mpr (size_spec fs).1) (old_equinum R (size_spec fs).2))
  have w := carry_weight R wt
  rw [num_one,← num_eq] at w
  exact weight_unique w wt'

theorem first_mass (R : RandomOver V W k) (P : Data V V.omega x b c f g)
    (P' : Data W W.omega x' b' c' f' g') (mr : V.Map r V.omega V.two)
    (mr' : W.Map r' W.omega W.two) (mn : V.mem n V.omega)
    (left : ∀ z, V.mem z d ↔ V.mem z x ∧ FirstBit V z r n)
    (right : ∀ z, W.mem z d' ↔ W.mem z x' ∧ FirstBit W z r' (R.old n))
    (eq : V.atPair r n V.one ↔ W.atPair r' (R.old n) W.one) :
    R.old (V.app g d) = W.app g' d' := by
  by_cases h : V.atPair r n V.one
  · have mn' := (old_nat R _).mpr mn
    obtain ⟨a,ma,st⟩ := below_step mr mn
    obtain ⟨a',ma',st'⟩ := below_step mr' mn'
    have cy := step_cylinder P'.alg.1 mr' mn' (eq.mp h) right st'
    rw [← lift_succ] at ma' cy
    exact cylinder_mass R P P' (V.laws.infinity.1.2 _ mn) ma ma'
      (step_cylinder P.alg.1 mr mn h left st) cy
  have e := V.laws.ext d V.empty (fun z => iff_of_false
    (fun m => h (((left _).mp m).2.2.1)) (V.laws.empty_spec z))
  have e' := W.laws.ext d' W.empty (fun z => iff_of_false
    (fun m => h (eq.mpr (((right _).mp m).2.2.1))) (W.laws.empty_spec z))
  rw [e,e',P.empty,P'.empty,lift_empty]

end
end IU11121.Spectra.FreshRows
