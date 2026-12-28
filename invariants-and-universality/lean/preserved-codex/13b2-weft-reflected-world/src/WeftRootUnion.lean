import WeftZero
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}

theorem root_union (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (g : Generic (internalOrder s.it.orderOn) G) (W : Stock (s.world g))
    (tab : DyadicTables T D₀ V.empty s.site (s.before g) W)
    (z : Generic (tripleOrder W) (s.active g W)) (x y : V.obj) :
    let u := factor_first z
    let e := checkInclusion s.site (s.before g)
    rootValue V Q₀ R₀ G x y ↔ (Ext u).atPair (Dyadic.F u) (ck u (e.j x)) (ck u (e.j y)) := by
  intro u e
  rw [f_bit]
  constructor
  · rintro ⟨p,m,v,t,h⟩
    obtain ⟨b,a,f,k⟩ := (root_label s g _ _ _).mp h
    have d := s.active_name g W tab m t
    rw [f] at d
    exact ⟨_,projects z d,k⟩
  rintro ⟨p,⟨q,⟨a,d,b,v,t,l⟩,qp⟩,i⟩
  obtain ⟨r,c,_,_,_,k⟩ := l.1
  rw [k] at l
  have j := first_of_step l
  exact ⟨d,b,v,t,(root_label s g _ _ _).mpr ⟨r,c,k,j.2.2 _ (qp.2.2 _ i)⟩⟩

theorem root_total (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (g : Generic (internalOrder s.it.orderOn) G)
    (h : V.mem x (C V)) :
    ∃ y, V.mem y (C V) ∧ rootValue V Q₀ R₀ G x y ∧ ∀ b, rootValue V Q₀ R₀ G x b → b = y := by
  obtain ⟨W⟩ := stock_exists (s.world g)
  obtain ⟨_,_,_,tab,_,z,_⟩ := m.evaluated g W
  let u := factor_first z
  let e := checkInclusion s.site (s.before g)
  obtain ⟨j,_,t,l⟩ := zero_map s g
  obtain ⟨y,p,b₀⟩ := generic_value u (old_real e h)
  have q := (f_bit u (e.j x) y).mpr b₀
  have i : V.mem (j.j y) (C V) := old_real j p
  have v : e.j (j.j y) = y := l _
  have w := root_union s g W tab z
  refine ⟨_,i,(w _ _).mpr ?_,?_⟩
  · rw [v]
    exact q
  intro b a
  have r := map_at (f_total u) ((w _ _).mp a)
  have c := (map_at (f_total u) q).symm.trans r
  exact ((t b).symm.trans (congrArg j.j ((checkInclusion (pres _) u).inj _ _ c.symm)))

end IU13B2.Dyadic.InternalTree.Loom
