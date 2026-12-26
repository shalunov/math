import SitesJoin224
import IU222Scope
open IU16410 IU823FO IU222FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {M : Model.{u}} {I J a b r i H L G T U f : M.obj}

theorem square (c : CountableIn M J) : CountableIn M (IU224.Cross M J J) := by
  obtain ⟨t,u,v⟩ := c
  let k := fun x => asN M (read M t x)
  let n := fun z => cp (k (IU224.fst M z)) (k (IU224.snd M z))
  have d : Num (base M) n := by
    unfold n k IU224.fst IU224.snd
    apply Num.cp <;> apply Num.norm <;> apply V.rd <;>
      first | exact V.const _ | (apply V.pick; exact V.const _; fo)
  have ex (z) (h : M.mem z (IU224.Cross M J J)) :
      ∃ x y, M.mem x J ∧ M.mem y J ∧ z = M.ordered x y := by
    unfold IU224.Cross at h
    exact ((IU224.on_iff _ (p:=fun z => ∃ x y, M.mem x J ∧ M.mem y J ∧
      z = M.ordered x y) (by fo) _).mp h).2
  have b (x) (h : M.mem x J) : (k x).v = read M t x := congrArg N.v (asN_v ⟨_,u x h⟩)
  have a := array_spec (I:=IU224.Cross M J J) d.v
  refine ⟨_,fun z hz => by rw [array_read a hz]; exact (n z).ok,?_⟩
  intro z w hz hw e
  rw [array_read a hz,array_read a hw] at e
  obtain ⟨i,j,hi,hj,rfl⟩ := ex _ hz
  obtain ⟨p,q,hp,hq,rfl⟩ := ex _ hw
  simp only [n,(IU224.parts i j).1,(IU224.parts i j).2,
    (IU224.parts p q).1,(IU224.parts p q).2] at e
  obtain ⟨s,t'⟩ := cp_inj (N.ext e)
  rw [v _ _ hi hp (by rw [← b i hi,← b p hp,s]),v _ _ hj hq (by rw [← b j hj,← b q hq,t'])]

theorem placements (m : FairFacts M) (c : CountableIn M J) (act : IU224.Action M J H)
    (hb : Rows M J b) (p : IU224.Preserves M J H b)
    (s : Head M J L) {A : M.obj}
    (full : Typical M L (fun r => M.mem (IU224.draw M L (IU224.restrict M L b) r) A)) :
    Typical M J (fun r => ∀ y, M.mem y (IU224.sample M J H b r) →
      M.mem (IU224.restrict M L y) A) := by
  let D₀ := fun h => IU224.restrict M L h
  let P := fun z r => (∃ h, M.mem h H ∧ z = D₀ h) →
    M.mem (IU224.along M L z (IU224.draw M J b r)) A
  have d : D (base M).up (fun t => P t.1 t.2) := by
    unfold P D₀ IU224.restrict IU224.along
    apply D.imp
    · fo; apply IU224.graphV; fo
    apply V.mem
    · apply IU224.graphV; apply V.rd
      · apply IU224.drawV; fo
      fo
    exact V.const _
  have test (z) (_ : Head M (IU224.Cross M J J) z) : Typical M J (P z) := by
    by_cases e : ∃ h, M.mem h H ∧ z = D₀ h
    · obtain ⟨h,hh,rfl⟩ := e
      obtain ⟨g,_,e⟩ := act.inv _ hh
      have r (x) (hx : M.mem x L) : read M (D₀ h) x = read M h x :=
        IU224.lookup ((V.const h).rd (V.root _)) hx
      have inj (x y) (hx : M.mem x L) (hy : M.mem y L)
          (u : read M (D₀ h) x = read M (D₀ h) y) : x = y := by
        rw [r x hx,r y hy] at u
        rw [← (e x (s.1 x hx)).2,u,(e y (s.1 y hy)).2]
      apply (pullRows full (IU224.rest_maps s.1 (act.maps _ hh)) inj).imp
      intro t ht v _
      have eq (w) : IU224.along M L (D₀ h) w = IU224.along M L h w :=
        array_eq (array_spec (by fo)) (array_spec (by fo)) (fun x hx => by rw [r x hx])
      rw [eq,IU224.move_draw act (raw.mp hb) p hh s.1 (raw.mp ht),← eq]
      exact v
    exact typical_all (fun _ _ z => (e z).elim)
  apply (m.simultaneous c (heads_countable (square c)) P d
    (fun z hz => test z ((head_spec _ _ _).mp hz))).imp
  intro r hr u y hy
  obtain ⟨my,g,hg,k⟩ := (IU224.orbit_mem _ _ _ _).mp hy
  obtain ⟨h,hh,inv⟩ := act.inv _ hg
  have graph : ArrayOf M L (read M h) (D₀ h) := array_spec (by fo)
  have hz : Head M (IU224.Cross M J J) (D₀ h) := by
    refine ⟨?_,fin_image s.2 ((V.root _).ord ((V.const h).rd (V.root _))) graph⟩
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (graph z).mp hz
    exact (IU224.cross_mem _ _ _ _).mpr ⟨s.1 _ hx,(act.maps _ hh).1 _ (s.1 _ hx)⟩
  have w := u (D₀ h) ((head_spec _ _ _).mpr hz) ⟨h,hh,rfl⟩
  have eq : IU224.restrict M L y = IU224.along M L (D₀ h) (IU224.draw M J b r) := by
    apply array_eq (f:=read M y) (p:=fun i => read M (IU224.draw M J b r) (read M (D₀ h) i))
      (array_spec (by fo)) (array_spec (by fo))
    intro x hx
    rw [array_read graph hx,← k _ ((act.maps _ hh).1 _ (s.1 _ hx)),(inv x (s.1 x hx)).1]
  rwa [eq]

end Joined224
