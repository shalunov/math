import IU11121RowsBandLift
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


theorem combine_inter (V : ZFCModel.{0}) (P Q : Prop) :
    Combine V V.empty P Q ↔ P ∧ Q := by simp [Combine]

theorem carry_intersection (R : RandomOver V W k) {x' y' z' : W.obj}
    (hx : R.old x = x') (hy : R.old y = y')
    (h : ∀ q, V.mem q z ↔ V.mem q x ∧ V.mem q y)
    (h' : ∀ q, W.mem q z' ↔ W.mem q x' ∧ W.mem q y') : R.old z = z' := by
  subst x' y'
  apply W.laws.ext
  intro q
  rw [h']
  constructor
  · intro m
    obtain ⟨t,mt,rfl⟩ := (R.membership _ _).mp m
    rw [lift_mem,lift_mem]
    exact (h _).mp mt
  rintro ⟨mx,my⟩
  obtain ⟨t,mt,rfl⟩ := (R.membership _ _).mp mx
  exact (lift_mem R _ _).mpr ((h _).mpr ⟨mt,(lift_mem R _ _).mp my⟩)

theorem difference_law (pr : Probability V.toSets i b μ) (ma : V.mem a b) (me : V.mem e b)
    (sub : V.sub e a) (diff : Diff V.toSets a e t) :
    V.mem t b ∧ Add V.toSets (V.app μ e) (V.app μ t) (V.app μ a) := by
  have mt := pr.1.2.2.1 _ _ _ ma me diff
  refine ⟨mt,pr.2.2.2.2.2.1 _ _ _ me mt (fun z m h => ((diff _).mp h).2 m) ?_⟩
  intro z
  rw [diff]
  have := sub z
  tauto

theorem lower_difference (R : RandomOver V W k) {i' b' μ' a' e' : W.obj}
    (lb : Leb V.toSets i b μ) (lb' : Leb W.toSets i' b' μ')
    (ma : V.mem a b) (ma' : W.mem a' b') (me : V.mem e b) (me' : W.mem e' b')
    (da : LowerSet V i a) (da' : LowerSet W i' a') (de : LowerSet V i e) (de' : LowerSet W i' e')
    (ea : R.old (V.app μ a) = W.app μ' a') (ee : R.old (V.app μ e) = W.app μ' e') :
    ∃ t t', V.mem t b ∧ W.mem t' b' ∧ Diff V.toSets a e t ∧ Diff W.toSets a' e' t' ∧
      R.old (V.app μ t) = W.app μ' t' := by
  obtain ⟨u,mu,_,iu,cu⟩ := combine_nested lb ma me da de V.empty
  obtain ⟨u',mu',_,iu',cu'⟩ := combine_nested lb' ma' me' da' de' W.empty
  have eu := carry_intersection (z := V.app μ u) (z' := W.app μ' u') R ea ee
    (fun z => (cu z).trans (combine_inter V _ _)) (fun z => (cu' z).trans (combine_inter W _ _))
  obtain ⟨t,diff⟩ := difference V.laws a u
  obtain ⟨t',diff'⟩ := difference W.laws a' u'
  obtain ⟨mt,l⟩ := difference_law lb.2.1 ma mu (fun z h => ((iu _).mp h).1 rfl |>.1) diff
  obtain ⟨mt',l'⟩ := difference_law lb'.2.1 ma' mu' (fun z h => ((iu' _).mp h).1 rfl |>.1) diff'
  refine ⟨t,t',mt,mt',?_,?_,?_⟩
  · intro z;rw [diff,iu,combine_inter];tauto
  · intro z;rw [diff',iu',combine_inter];tauto
  have c := lb.2.1.2.2.1
  have lift := carry_sum R (c _ mu) (c _ mt) (c _ ma) l
  rw [eu,ea] at lift
  have w := lb'.2.1.2.2.1
  exact cancel_add (w _ mu') (carry_cut R (c _ mt)) (w _ mt') (w _ ma') lift l'

theorem split_probe (mf : V.Map f V.omega Q) (md : V.mem d V.omega)
    (dif : Diff V.toSets d s t) (cap : Intersection V.toSets d s a) (x : V.obj) :
    Probe V f d s x ↔ Band V f V.empty t x ∧ ¬ Band V f V.one a x := by
  have edge (j) (m : V.mem j d) := (mf.2 _ (V.omega_ord.1 _ md _ m)).2
  constructor
  · intro pr
    refine ⟨⟨?_,fun ne => (ne rfl).elim⟩,?_⟩
    · intro _ j h
      obtain ⟨m,n⟩ := (dif _).mp h
      exact mt (pr j _ m (edge j m)).mpr n
    intro yes
    obtain ⟨j,m,no⟩ := yes.2 (Forcing.one_ne V.laws)
    obtain ⟨mj,h⟩ := (cap _).mp m
    exact no ((pr _ _ mj (edge _ mj)).mp h)
  rintro ⟨lo,hi⟩ j q m e
  rw [← map_at mf e]
  constructor
  · intro h
    by_contra no
    exact hi ⟨fun eq => (Forcing.one_ne V.laws eq).elim,fun _ => ⟨j,(cap _).mpr ⟨m,h⟩,no⟩⟩
  intro h
  by_contra no
  exact lo.1 rfl j ((dif _).mpr ⟨m,no⟩) h

end
end IU11121.Spectra.FreshRows
