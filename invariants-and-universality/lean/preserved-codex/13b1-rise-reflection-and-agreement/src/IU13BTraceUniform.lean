import IU13BCertMatrix
import CrossNames

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000


include L

/-- A single ground name implements a formula-defined subset of a
named set simultaneously in every generic extension. -/
theorem restrict (a : M.obj) (φ : Formula) (s : ℕ → M.obj) :
    ∃ n, ∀ {G}, ∀ g : Generic P G, ∀ z,
      g.mem z (g.name n) ↔ g.mem z (g.name a) ∧ φ.holds g.mem (push z (g.name ∘ s)) := by
  obtain ⟨T,hT⟩ := M.cartesian (childBound M a) L.carrier
  obtain ⟨n,_,d⟩ := subset_code L a T hT φ s
  refine ⟨n,?_⟩
  intro G g z
  rw [g.members]
  constructor
  · rintro ⟨u,p,hp,m,rfl⟩
    obtain ⟨⟨q,l,e⟩,t⟩ := (d _ _).mp m
    exact ⟨(g.members _ _).mpr ⟨u,q,g.weaker _ hp _ l,e,rfl⟩,
      on_push g u s ▸ (g.truth _ _).mpr ⟨p,hp,t⟩⟩
  rintro ⟨m,h⟩
  obtain ⟨u,q,hq,e,rfl⟩ := (g.members _ _).mp m
  rw [←on_push] at h
  obtain ⟨p,hp,k⟩ := (g.truth _ _).mp h
  obtain ⟨r,hr,rp,rq⟩ := g.directed _ hp _ hq
  exact ⟨u,r,hr,(d _ _).mpr ⟨⟨q,rq,e⟩,monotone P _ _ k rp⟩,rfl⟩

theorem all_names (B : M.obj) :
    ∃ Y, ∀ {G}, ∀ g : Generic P G, ∀ z, g.mem z (g.name Y) ↔
      ∃ n, M.mem n B ∧ g.name n = z := by
  obtain ⟨Y,h⟩ := M.cartesian B L.carrier
  refine ⟨Y,?_⟩
  intro G g z
  rw [g.members]
  constructor
  · rintro ⟨n,_,_,m,rfl⟩
    exact ⟨n,((product_entry h _ _).mp m).1,rfl⟩
  rintro ⟨n,b,rfl⟩
  obtain ⟨p,hp⟩ := g.nonempty
  exact ⟨n,p,hp,(product_entry h _ _).mpr ⟨b,(L.valid _).mpr (g.valid _ hp)⟩,rfl⟩

/-- Uniform name for the entire internal powerset, including all
subsets added by forcing. -/
theorem powers (a : M.obj) :
    ∃ n, ∀ {G}, ∀ g : Generic P G, g.name n = (extension L g).power (g.name a) := by
  obtain ⟨T,hT⟩ := M.cartesian (childBound M a) L.carrier
  obtain ⟨Y,l⟩ := all_names L (M.power T)
  obtain ⟨n,d⟩ := restrict L Y (Syntax.subset 0 1) (M.env a)
  refine ⟨n,?_⟩
  intro G g
  apply (extension L g).laws.ext
  intro z
  refine (d g _).trans (Iff.trans ?_ ((extension L g).laws.power_spec _ _).symm)
  refine and_iff_right_of_imp ?_
  intro sub
  obtain ⟨v,b,h⟩ := subset_valued L g _ _ hT (.mem 0 1) (fun _ => z)
  exact (l g _).mpr ⟨v,b,extensional L g _ _ fun q =>
    (h q).trans ⟨fun e => e.2,fun e => ⟨sub q e,e⟩⟩⟩

theorem base_names :
    ∃ o c, ∀ {G}, ∀ g : Generic P G,
      g.name o = (extension L g).omega ∧ g.name c = (extension L g).power (extension L g).omega := by
  obtain ⟨o,h⟩ := labels_total M L.carrier M.omega
  obtain ⟨c,k⟩ := powers L o
  refine ⟨o,c,?_⟩
  intro G g
  have i : g.name o = (extension L g).omega := (check_eq L g h).symm.trans
    (IU13B2.Dyadic.Cross.checkInclusion L g).natural
  exact ⟨i,(k g).trans (congrArg (extension L g).power i)⟩

end IU13B1.TraceName
