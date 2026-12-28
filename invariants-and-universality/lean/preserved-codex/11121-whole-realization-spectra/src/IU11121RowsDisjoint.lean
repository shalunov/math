import IU11121RowsAdherence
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


def Pieces (V : ZFCModel.{0}) (b a p : V.obj) :=
  V.Map p V.omega b ∧ UnionSeq V.toSets p a ∧
    ∀ n m x, V.mem n V.omega → V.mem m V.omega →
      V.mem x (V.app p n) → V.mem x (V.app p m) → n = m

theorem disjointify (sig : Sigma V.toSets i b) (mf : V.Map f V.omega b)
    (un : UnionSeq V.toSets f a) :
    ∃ p, Pieces V b a p ∧ ∀ n, V.mem n V.omega → V.sub (V.app p n) (V.app f n) := by
  obtain ⟨g,pref,read⟩ := IU11122.measurable_prefixes sig mf
  obtain ⟨R,hR⟩ := V.relate V.omega b (push f (V.env g))
    (fun s => ∃ x y, V.atPair (s 2) (s 0) x ∧ V.atPair (s 3) (s 0) y ∧ Diff V.toSets x y (s 1))
    (by unfold Diff; int16410)
  obtain ⟨p,mp,ev⟩ := select hR (by
    intro n mn
    obtain ⟨t,ht⟩ := difference V.laws (V.app f n) (V.app g n)
    exact ⟨_,sig.2.2.1 _ _ _ (mf.2 _ mn).1 (pref.1.2 _ mn).1 ht,_,_,(mf.2 _ mn).2,
      (pref.1.2 _ mn).2,ht⟩)
  have dif (n) (mn : V.mem n V.omega) : Diff V.toSets (V.app f n) (V.app g n) (V.app p n) := by
    obtain ⟨x,y,hx,hy,d⟩ := ev n mn
    change V.atPair f n x at hx
    change V.atPair g n y at hy
    rw [map_at mf hx,map_at pref.1 hy]
    exact d
  have sub (n) (mn : V.mem n V.omega) : V.sub (V.app p n) (V.app f n) := fun _ m =>
    ((dif _ mn _).mp m).1
  refine ⟨_,⟨mp,?_,?_⟩,sub⟩
  · intro x
    rw [un]
    refine ⟨?_,fun ⟨_,mn,m⟩ => ⟨_,mn,sub _ mn _ m⟩⟩
    rintro ⟨n,mn,m⟩
    obtain ⟨s,hs⟩ := V.cut V.omega (push f (V.env x))
      (fun z => ∃ t, V.atPair (z 1) (z 0) t ∧ V.mem (z 2) t) (by int16410)
    obtain ⟨j,mj,first⟩ := V.laws.foundation s
      (nonempty_set ((hs _).mpr ⟨mn,_,(mf.2 _ mn).2,m⟩))
    obtain ⟨jw,t,h,hit⟩ := (hs _).mp mj
    refine ⟨_,jw,(dif _ jw _).mpr ⟨by rw [map_at mf (show V.atPair f j t from h)];exact hit,?_⟩⟩
    intro bad
    obtain ⟨l,lj,mem⟩ := (read _ jw x).mp bad
    have lw := V.omega_ord.1 _ jw _ lj
    exact first _ lj ((hs _).mpr ⟨lw,_,(mf.2 _ lw).2,mem⟩)
  intro n m x mn mm a b
  rcases V.omega_ord.2.2 _ _ mn mm with eq|lt|gt
  · exact eq
  · exact (((dif _ mm _).mp b).2 ((read _ mm _).mpr ⟨_,lt,sub _ mn _ a⟩)).elim
  exact (((dif _ mn _).mp a).2 ((read _ mn _).mpr ⟨_,gt,sub _ mm _ b⟩)).elim

theorem null_pieces (pr : Probability V.toSets i b μ) (ma : V.mem a b)
    (mp : V.Map p V.omega b) (cov : ∀ x, V.mem x a → ∃ n, V.mem n V.omega ∧ V.mem x (V.app p n))
    (small : ∀ n t, V.mem n V.omega → Intersection V.toSets a (V.app p n) t →
      V.app μ t = V.empty) : V.app μ a = V.empty := by
  obtain ⟨R,hR⟩ := V.relate V.omega b (push p (V.env a))
    (fun s => ∃ e, V.atPair (s 2) (s 0) e ∧ Intersection V.toSets (s 3) e (s 1))
    (by unfold Intersection;int16410)
  obtain ⟨f,mf,ev⟩ := select hR (by
    intro n mn
    obtain ⟨t,mt,ct⟩ := cap_meas pr.1 ma (mp.2 _ mn).1
    exact ⟨_,mt,_,(mp.2 _ mn).2,ct⟩)
  have rd (n) (mn : V.mem n V.omega) : Intersection V.toSets a (V.app p n) (V.app f n) := by
    obtain ⟨e,h,k⟩ := ev n mn
    rw [map_at mp (show V.atPair p n e from h)]
    exact k
  exact (null_sequence pr mf (fun _ m => small _ _ m (rd _ m))
    (fun x => ⟨fun m => by
      obtain ⟨n,mn,hit⟩ := cov _ m
      exact ⟨_,mn,(rd _ mn _).mpr ⟨m,hit⟩⟩,
      fun ⟨_,mn,h⟩ => ((rd _ mn _).mp h).1⟩)).2

end
end IU11121.Spectra.FreshRows
