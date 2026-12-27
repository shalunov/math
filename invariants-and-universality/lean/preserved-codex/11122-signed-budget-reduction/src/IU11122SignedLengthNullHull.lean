import IU11122LengthEnclosure

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

/-- One internal sequence of measurable supersets, with the actual mass
tested by graph membership. Zero is an unrestricted index. -/
theorem reciprocal_enclosures (pr : Probability V.toSets S c η)
    (sub : V.sub Z S)
    (small : ∀ m : N V, 0 < m → ∃ u, V.mem u c ∧ V.sub Z u ∧
      ¬ V.mem (frac 1 m) (V.app η u)) :
    ∃ f, V.Map f V.omega c ∧ (∀ n, V.mem n V.omega → V.sub Z (V.app f n)) ∧
      ∀ m : N V, 0 < m → ¬ V.mem (frac 1 m) (V.app η (V.app f m.val)) := by
  obtain ⟨_,mh⟩ := pr.2.1
  obtain ⟨r,rel⟩ := V.relate V.omega c (push Z (push η (push V.empty (V.env V.one))))
    (fun z => V.sub (z 2) (z 1) ∧ ∃ t, V.atPair (z 3) (z 1) t ∧
      (z 0 = z 4 ∨ ¬ V.mem (V.ordered (z 5) (z 0)) t)) (by sets16410)
  change V.Rel V.omega c r (fun n u => V.sub Z u ∧ ∃ t, V.atPair η u t ∧
    (n = V.empty ∨ ¬ V.mem (V.ordered V.one n) t)) at rel
  obtain ⟨f,mf,sel⟩ := select rel (by
    intro n mn
    by_cases eq : n = V.empty
    · exact ⟨_,pr.1.2.1,sub,_,(mh.2 _ pr.1.2.1).2,.inl eq⟩
    obtain ⟨u,mu,su,no⟩ := small ⟨n,mn⟩ (N.pos.mpr eq)
    exact ⟨u,mu,su,_,(mh.2 _ mu).2,.inr no⟩)
  refine ⟨f,mf,fun n mn => (sel n mn).1,fun m hm => ?_⟩
  obtain ⟨t,h,k⟩ := (sel _ m.num).2
  rw [map_at mh h]
  exact k.resolve_left (N.pos.mp hm)

/-- Every internal length-null subset of the signed carrier, measurable
or otherwise, has a measurable null hull for every SignedRayLaw. -/
theorem length_null_hull (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (sub : V.sub Z S) (null : LebesgueLengthNull V Z) :
    ∃ u, V.mem u c ∧ V.app η u = V.empty ∧ V.sub Z u := by
  obtain ⟨f,mf,encl,small⟩ := reciprocal_enclosures law.1 sub
    (small_length_enclosures hs rc law sub null)
  obtain ⟨u,mu,read⟩ := cover_intersection law.1.1 mf
  refine ⟨u,mu,?_,fun z mz => (read z).mpr ⟨sub _ mz,fun n mn => encl _ mn _ mz⟩⟩
  by_contra ne
  obtain ⟨m,hm,mem⟩ := (nonempty_reciprocal_iff (law.1.2.2.1 _ mu)).mp ne
  exact small m hm (measure_mono law.1 mu (mf.2 _ m.num).1
    (fun z mz => ((read z).mp mz).2 _ m.num) _ mem)

theorem length_positive_of_no_null_hull (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (sub : V.sub Z S) (pos : NoNullHull V c η Z) :
    ¬ LebesgueLengthNull V Z := fun null => pos (length_null_hull hs rc law sub null)

end
end IU11122
