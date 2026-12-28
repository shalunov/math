import IU13BRunBoundedTrace

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


open IU13B2.Dyadic.Fragment

/-- The bounded extension already contains the active filter at a,
even when we have no tail isomorphism onto a new Rise system. -/
theorem between (s : Cross.Stage V P L T D Q R a)
    (g : Generic (internalOrder s.it.orderOn) G) (w : Stock (s.world g))
    {K : ZFCModel.{0}} (m : Inclusion V K) (u : Inclusion (s.world g) K)
    (eval : ∀ x, u.j ((s.before g).name x) =
      interpret K (u.j (filterObj s.site (s.before g))) (m.j x))
    {F : K.obj} (fil : Visible m F (segment V G R)) :
    ∃ Y, Visible u Y (s.active g w) := by
  obtain ⟨H,d,i⟩ := ground_transitive_cover V R
  obtain ⟨B⟩ := triple_presentation w
  obtain ⟨_,f,l⟩ := Read.evaluate (trans_image m d) (u.j (filterObj s.site (s.before g)))
  obtain ⟨S,k⟩ := K.cut (u.j B.carrier)
    (push F (push (m.j a) (push f (K.env (u.j B.edges)))))
    (fun r => ∃ p x t, K.mem p (r 1) ∧ K.atPair p (r 2) x ∧
      K.atPair (r 3) x t ∧ K.atPair (r 4) t (r 0)) (by int16410)
  have row (p x) (b : V.mem p R) (j : V.atPair p a x) :
      K.atPair f (m.j x) (u.j ((s.before g).name x)) := by
    have t := (m.mem _ _).mpr (Fragment.components d (d _ (d _ i _ b) _ j)).2
    rw [eval,interpret,←(interprets _ _ _).choose_spec _ _ _ l t]
    exact (l.map.2 _ t).2
  change ∀ z, K.mem z S ↔ K.mem z (u.j B.carrier) ∧
    ∃ p x t, K.mem p F ∧ K.atPair p (m.j a) x ∧ K.atPair f x t ∧ K.atPair (u.j B.edges) t z at k
  refine ⟨S,?_⟩
  intro z
  rw [k,u.members]
  constructor
  · rintro ⟨⟨v,_,rfl⟩,p,x,t,b,j,l₀,h⟩
    obtain ⟨p,y,rfl⟩ := (fil _).mp b
    obtain ⟨x,_,rfl⟩ := (m.members _ _).mp ((components (trans_image m d)
      (by exact (trans_image m d) _ ((m.mem _ _).mpr (d _ i _ y.2)) _ j)).2)
    have j₀ := (m.graph _ _ _).mp j
    obtain rfl := (map_at l.map l₀).symm.trans (map_at l.map (row p x y.2 j₀))
    exact ⟨_,⟨p,y,x,j₀,(B.edge _ _).mp ((u.graph _ _ _).mp h)⟩,rfl⟩
  rintro ⟨v,⟨p,y,x,j,l₀⟩,rfl⟩
  exact ⟨⟨v,(B.valid _).mpr l₀.2.1,rfl⟩,_,_,_,(fil _).mpr ⟨p,y,rfl⟩,(m.graph _ _ _).mpr j,
    row _ _ y.2 j,(u.graph _ _ _).mpr ((B.edge _ _).mpr l₀)⟩

end IU13B1.RealRun
