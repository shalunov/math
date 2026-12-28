import RelayStageMajorantNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

theorem actual_stage_descending {L J A I X : V.obj}
    (d : ActualElementaryDiagram V L J)
    (bound : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (im : V.Map I V.omega V.omega) (xm : V.Map X V.omega A)
    (inStage : ∀ n, V.mem n V.omega → V.mem (V.app X n) (V.app L (V.app I n)))
    (desc : ∀ n, V.mem n V.omega → LimitEvent V L J false
      (V.app I (V.succ n)) (V.app X (V.succ n)) (V.app I n) (V.app X n)) :
    ∃ K Y, V.Map K V.omega V.omega ∧ V.Map Y V.omega A ∧
      (∀ n, V.mem n V.omega → V.mem (V.app Y n) (V.app L (V.app K n))) ∧
      (∀ n, V.mem n V.omega → V.mem (V.app K n) (V.app K (V.succ n))) ∧
      ∀ n f, V.mem n V.omega → StageArrow V J (V.app K n) (V.app K (V.succ n)) f →
        V.mem (V.app Y (V.succ n)) (V.app f (V.app Y n)) := by
  obtain ⟨K,km,cover,inc⟩ := actual_stage_majorant im
  obtain ⟨Y,yr⟩ := V.relate V.omega A (push I (push K (push J (V.env X))))
    (fun q => ∃ i k p f x, V.atPair (q 2) (q 0) i ∧ V.atPair (q 3) (q 0) k ∧
      p = V.ordered i k ∧ V.atPair (q 4) p f ∧ V.atPair (q 5) (q 0) x ∧
      V.atPair f x (q 1)) (by sets16410)
  change V.Rel V.omega A Y (fun n y => ∃ i k p f x, V.atPair I n i ∧ V.atPair K n k ∧
      p = V.ordered i k ∧ V.atPair J p f ∧ V.atPair X n x ∧ V.atPair f x y) at yr
  have norm n y (nw : V.mem n V.omega) (r : ∃ i k p f x, V.atPair I n i ∧ V.atPair K n k ∧
      p = V.ordered i k ∧ V.atPair J p f ∧ V.atPair X n x ∧ V.atPair f x y) :
      ∀ f, StageArrow V J (V.app I n) (V.app K n) f → y = V.app f (V.app X n) := by
    intro f g
    obtain ⟨i,k,p,h,x,ni,nk,pp,pf,nx,xy⟩ := r
    rw [← map_at im ni, ← map_at km nk] at pp
    rw [← map_at xm nx] at xy
    have hh : StageArrow V J (V.app I n) (V.app K n) h := ⟨p,pp,pf⟩
    have ef := d.unique _ _ _ _ hh g
    subst h
    exact (map_at (d.admissible _ _ _ (im.2 _ nw).1 (km.2 _ nw).1 (cover _ nw) g).1 xy).symm
  obtain ⟨ym,yread⟩ := yr.map (by
    intro n nw
    obtain ⟨f,ff⟩ := d.arrow _ _ (im.2 _ nw).1 (km.2 _ nw).1 (cover _ nw)
    obtain ⟨p,pp,pf⟩ := ff
    have fe := d.admissible _ _ _ (im.2 _ nw).1 (km.2 _ nw).1 (cover _ nw) ⟨p,pp,pf⟩
    have fx := fe.1.2 _ (inStage _ nw)
    refine ⟨_,bound _ (km.2 _ nw).1 _ fx.1,⟨_,_,p,f,_,(im.2 _ nw).2,(km.2 _ nw).2,pp,pf,(xm.2 _ nw).2,fx.2⟩,?_⟩
    intro y _ r
    exact norm n y nw r f ⟨p,pp,pf⟩)
  have reads n (nw : V.mem n V.omega) f
      (ff : StageArrow V J (V.app I n) (V.app K n) f) : V.app Y n = V.app f (V.app X n) :=
    norm n _ nw (yread n nw) f ff
  refine ⟨K,Y,km,ym,?_,inc,?_⟩
  · intro n nw
    obtain ⟨f,ff⟩ := d.arrow _ _ (im.2 _ nw).1 (km.2 _ nw).1 (cover _ nw)
    rw [reads n nw f ff]
    exact ((d.admissible _ _ _ (im.2 _ nw).1 (km.2 _ nw).1 (cover _ nw) ff).1.2 _ (inStage _ nw)).1
  · intro n f nw ff
    have sw := V.laws.infinity.1.2 _ nw
    have rw := (km.2 _ sw).1
    have kn := cover _ nw
    have ks := cover _ sw
    have kl : StageLE V (V.app K n) (V.app K (V.succ n)) := .inr (inc _ nw)
    have kr := stageLE_trans rw kn kl
    obtain ⟨g,gg⟩ := d.arrow _ _ (im.2 _ nw).1 (km.2 _ nw).1 kn
    obtain ⟨u,uu⟩ := d.arrow _ _ (im.2 _ sw).1 rw ks
    obtain ⟨v,vv⟩ := d.arrow _ _ (im.2 _ nw).1 rw kr
    have e := (limit_event_at_arbitrary_receiver d (im.2 _ sw).1 (im.2 _ nw).1 rw ks kr
        (inStage _ sw) (inStage _ nw)).mp (desc _ nw)
    have m := (event_at_given_stage d (im.2 _ sw).1 (im.2 _ nw).1 rw ks kr uu vv
        (inStage _ sw) (inStage _ nw)).mp e
    have co := d.cocycle _ _ _ _ _ _ (im.2 _ nw).1 (km.2 _ nw).1 rw kn kl gg ff vv _ (inStage _ nw)
    rw [reads _ sw u uu, reads _ nw g gg, ← co]
    exact m

end IU13B2.Dyadic.InternalTree.Loom
