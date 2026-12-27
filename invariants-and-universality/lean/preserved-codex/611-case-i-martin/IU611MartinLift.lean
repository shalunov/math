import IU611MartinEvaluation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {N : Sets.{u}} [zn : ZF N] {J : Inclusion N M} {D' T L' F' G X Y W V : N.obj}

theorem graphBack (g : GraphOn M (J.up F') (J.up L')) : GraphOn N F' L' := by
  have inside (i) (k : N.mem i L') : ∃ y, J.up y = M.app (J.up F') (J.up i) := by
    obtain ⟨a,_,e⟩ := (J.members _ _).mp (g.2 _ (J.mem.mpr k))
    obtain ⟨b,_,p⟩ := (J.members _ a).mp
      (show M.mem (M.pair (J.up i) (M.app (J.up F') (J.up i))) (J.up a) from by
        rw [e];exact (z.pair_spec ..).mpr (.inr rfl))
    obtain ⟨y,_,l⟩ := (J.members _ b).mp
      (show M.mem (M.app (J.up F') (J.up i)) (J.up b) from by
        rw [p];exact (z.pair_spec ..).mpr (.inr rfl))
    exact ⟨y,l⟩
  have eq (i) (k : N.mem i L') :
      N.atPair F' i (N.app F' i) ∧ J.up (N.app F' i) = M.app (J.up F') (J.up i) := by
    obtain ⟨y,e⟩ := inside _ k
    have l := g.2 _ (J.mem.mpr k)
    rw [←e,J.edge] at l
    rw [zn.application _ _ _ l (fun _ p => J.injective
      (((val g (J.edge.mpr p)).2).trans e.symm))]
    exact ⟨l,e⟩
  refine ⟨?_,fun i hi => (eq i hi).1⟩
  intro a ha
  obtain ⟨_,k,p⟩ := g.1 _ (J.mem.mpr ha)
  obtain ⟨i,hi,rfl⟩ := (J.members _ _).mp k
  rw [←(eq i hi).2,←J.ordered] at p
  exact ⟨_,hi,J.injective p⟩

theorem evaluationUp (g : GraphOn N F' L') (h : Evaluation N D' T L' F' G X V) :
    Evaluation M (J.up D') (J.up T) (J.up L') (J.up F') (J.up G) (J.up X) (J.up V) := by
  refine ⟨J.sub.mpr h.1,fun s hs => ?_⟩
  obtain ⟨w,k,rfl⟩ := (J.members ..).mp hs
  rw [J.mem,h.2 _ k,J.mem,J.mem]
  refine or_congr (and_congr_right fun hl => ?_) (or_congr
    (and_congr_right fun _ => ?_) (and_congr_right fun _ => and_congr_right fun _ => ?_))
  · rw [J.evaluate g hl,J.sub]
  · constructor
    · rintro ⟨i,hi,c,p⟩
      exact ⟨_,J.mem.mpr hi,childIff.mpr c,fun e => p (J.mem.mp e)⟩
    rintro ⟨u,hu,c,p⟩
    obtain ⟨i,hi,rfl⟩ := (J.members ..).mp hu
    exact ⟨_,hi,childIff.mp c,fun e => p (J.mem.mpr e)⟩
  constructor
  · rintro ⟨i,hi,c,p⟩
    exact ⟨_,J.mem.mpr hi,childIff.mpr c,J.mem.mpr p⟩
  rintro ⟨u,hu,c,p⟩
  obtain ⟨i,hi,rfl⟩ := (J.members ..).mp hu
  exact ⟨_,hi,childIff.mp c,J.mem.mp p⟩

theorem digitUp (h : Digit N X Y V) : Digit M (J.up X) (J.up Y) (J.up V) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,_,rfl,rfl⟩
  · exact .inl ⟨J.empty,rfl⟩
  exact .inr ⟨oneUp J,_,J.succ, J.succ⟩

theorem zipUp (hx : N.Map X N.omega N.two) (hy : N.Map Y N.omega N.two)
    (k : Zip N X Y W) : Zip M (J.up X) (J.up Y) (J.up W) := by
  have h := J.mapUp k.1
  refine ⟨by rw [Baire,←J.omega];exact h,?_⟩
  intro i p q v a b d
  obtain ⟨l,hl,rfl⟩ := (J.members ..).mp (val (graph h) d).1
  rw [(val (J.graphUp (graph hx)) a).2,(val (J.graphUp (graph hy)) b).2,(val (graph h) d).2,
    J.evaluate (graph hx) hl,J.evaluate (graph hy) hl,J.evaluate (graph k.1) hl]
  exact digitUp (k.2 _ _ _ _ (hx.2 _ hl).2 (hy.2 _ hl).2 (k.1.2 _ hl).2)

end IU611.Martin
