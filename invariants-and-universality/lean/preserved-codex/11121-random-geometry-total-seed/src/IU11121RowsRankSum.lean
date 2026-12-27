import IU11121RowsBitsMass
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


variable {x' b' c' f' g' p' a' : W.obj}

theorem union_mass (R : RandomOver V W k) (P : Data V V.omega x b c f g)
    (P' : Data W W.omega x' b' c' f' g')
    (mp : V.Map p V.omega b) (mp' : W.Map p' W.omega b')
    (un : UnionSeq V.toSets p a) (un' : UnionSeq W.toSets p' a')
    (di : Apart V p) (di' : Apart W p')
    (eq : ∀ n, V.mem n V.omega → R.old (V.app g (V.app p n)) = W.app g' (W.app p' (R.old n))) :
    R.old (V.app g a) = W.app g' a' := by
  obtain ⟨s,tot⟩ := P.totals mp
  obtain ⟨_,ms⟩ := tot.1
  obtain ⟨ms',ev⟩ := lift_map R ms
  rw [lift_omega] at ms'
  have t' : Totals W g' p' (R.old s) := by
    refine ⟨⟨_,ms'⟩,?_,?_⟩
    · rw [← lift_empty R,ev _ V.laws.infinity.1.1,tot.2.1]
    intro n mn
    obtain ⟨m,mm,rfl⟩ := nat_old R mn
    have sm := V.laws.infinity.1.2 _ mm
    rw [ev _ mm,← lift_succ,ev _ sm,← eq m mm]
    have l := tot.2.2 m mm
    exact ⟨carry_cut R l.1,carry_sum R l.1 (P.cut (mp.2 _ mm).1) (tot.2.2 _ sm).1 l.2⟩
  apply W.laws.ext
  intro z
  rw [R.membership,P'.countable_additive mp' un' t' di']
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨n,mn,mq⟩ := (P.countable_additive mp un tot di q).mp hq
    exact ⟨_,(old_nat R _).mpr mn,by rw [ev _ mn,lift_mem];exact mq⟩
  rintro ⟨n,mn,h⟩
  obtain ⟨m,mm,rfl⟩ := nat_old R mn
  rw [ev _ mm] at h
  obtain ⟨q,mq,rfl⟩ := (R.membership _ _).mp h
  exact ⟨_,(P.countable_additive mp un tot di _).mpr ⟨m,mm,mq⟩,rfl⟩

theorem rank_terms (alg : Algebra V V.omega x b) (mr : V.Map r V.omega V.two)
    (low : LowerBits V x r a) :
    ∃ p, V.Map p V.omega b ∧ UnionSeq V.toSets p a ∧ Apart V p ∧
      ∀ n, V.mem n V.omega → ∀ z, V.mem z (V.app p n) ↔ V.mem z x ∧ FirstBit V z r n := by
  obtain ⟨T,hT⟩ := V.relate V.omega b (push x (V.env r))
    (fun z => ∀ t, V.mem t (z 1) ↔ V.mem t (z 2) ∧ FirstBit V t (z 3) (z 0))
    (by unfold FirstBit; treeCode V)
  obtain ⟨p,mp,ev⟩ := select hT (fun n mn => first_event alg r mn)
  refine ⟨p,mp,?_,?_,ev⟩
  · intro z
    rw [low]
    exact ⟨fun ⟨zx,n,hn,h⟩ => ⟨_,hn,(ev _ hn z).mpr ⟨zx,h⟩⟩,fun ⟨n,hn,h⟩ =>
      ⟨((ev _ hn z).mp h).1,n,hn,((ev _ hn z).mp h).2⟩⟩
  intro n mn i mi z hi hn
  have l : FirstBit V z r i := ((ev _ (V.omega_ord.1 _ mn _ mi) z).mp hi).2
  have u : FirstBit V z r n := ((ev _ mn z).mp hn).2
  exact Forcing.one_ne V.laws ((map_at mr l.2.1).symm.trans (map_at mr ((u.2.2 i mi _).mp l.1)))

theorem carry_rank (R : RandomOver V W k) (P : Data V V.omega x b c f g)
    (P' : Data W W.omega x' b' c' f' g') (rank : Ranks V x b g l)
    {l' : W.obj} (rank' : Ranks W x' b' g' l') (hr : V.mem r x) :
    R.old (V.app l r) = W.app l' (R.old r) := by
  have mr := (P.alg.1 _).mp hr
  have mr' := lift_stream R mr
  obtain ⟨a,_,la,ea⟩ := rank.2 _ hr
  obtain ⟨a',_,la',ea'⟩ := rank'.2 _ ((P'.alg.1 _).mpr mr')
  obtain ⟨p,mp,un,di,ev⟩ := rank_terms P.alg mr la
  obtain ⟨p',mp',un',di',ev'⟩ := rank_terms P'.alg mr' la'
  rw [ea,ea']
  apply union_mass R P P' mp mp' un un' di di'
  intro n mn
  apply first_mass R P P' mr mr' mn (ev _ mn) (ev' _ ((old_nat R _).mpr mn))
  have one : R.old V.one = W.one := by unfold Sets.one;rw [lift_succ,lift_empty]
  rw [← one,lift_edge]

end
end IU11121.Spectra.FreshRows
