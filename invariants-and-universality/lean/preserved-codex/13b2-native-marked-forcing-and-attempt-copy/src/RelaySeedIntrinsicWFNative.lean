import RelaySeedIntrinsicQuotientNative
import RelayBranchCopyWFNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def SeedOmegaIntersection (V : ZFCModel.{0}) (D F : V.obj) :=
  ∀ S, V.Map S V.omega F →
    ∃ i, V.mem i D ∧ ∀ n, V.mem n V.omega → V.mem i (V.app S n)

/-- Countable completeness in the given represented model makes the
intrinsic mod-seed quotient well-founded in the same model. No
precursor target ultrapower or external omega-standardness. -/
theorem intrinsic_quotient_wf_of_complete {D F A H U q μ : V.obj}
    (cc : SeedOmegaIntersection V D F)
    (stock : ∀ f, V.mem f H → V.Map f D A)
    (qm : V.Map q H U) (onto : V.Onto q H U)
    (rel : ∀ f g, V.mem f H → V.mem g H →
      (V.atPair μ (V.app q f) (V.app q g) ↔ modSeed V D F f g false)) :
    InternallyWellFounded V U μ := by
  by_contra bad
  obtain ⟨B,s,sub,sm,desc⟩ := internal_descending_sequence bad
  obtain ⟨P,p⟩ := V.relate V.omega H (push s (V.env q))
    (fun r => ∃ a, V.atPair (r 2) (r 0) a ∧ V.atPair (r 3) (r 1) a) (by sets16410)
  change V.Rel V.omega H P (fun n f => ∃ a, V.atPair s n a ∧ V.atPair q f a) at p
  obtain ⟨T,tm,tr⟩ := select p (by
    intro n nw
    have sn := sm.2 _ nw
    obtain ⟨f,fH,read⟩ := onto _ (sub _ sn.1)
    exact ⟨f,fH,_,sn.2,read ▸ (qm.2 _ fH).2⟩)
  have same n (nw : V.mem n V.omega) : V.app q (V.app T n) = V.app s n := by
    obtain ⟨a,sn,qa⟩ := tr n nw
    exact (map_at qm qa).trans (map_at sm sn).symm
  have tests n (nw : V.mem n V.omega) : modSeed V D F (V.app T (V.succ n)) (V.app T n) false := by
    have sw := V.laws.infinity.1.2 _ nw
    apply (rel _ _ (tm.2 _ sw).1 (tm.2 _ nw).1).mp
    simpa only [same _ sw,same _ nw] using desc n nw
  obtain ⟨Q,qr⟩ := V.relate V.omega F (push T (V.env D))
    (fun r => ∃ m f g, m = V.succ (r 0) ∧ V.atPair (r 2) m f ∧ V.atPair (r 2) (r 0) g ∧
      ∀ i, V.mem i (r 1) ↔ V.mem i (r 3) ∧
        ∃ x y, V.atPair f i x ∧ V.atPair g i y ∧ V.mem x y) (by sets16410)
  change V.Rel V.omega F Q (fun n C => ∃ m f g, m = V.succ n ∧
    V.atPair T m f ∧ V.atPair T n g ∧ ∀ i, V.mem i C ↔ V.mem i D ∧
      ∃ x y, V.atPair f i x ∧ V.atPair g i y ∧ V.mem x y) at qr
  obtain ⟨S,mm,rows⟩ := select qr (by
    intro n nw
    have sw := V.laws.infinity.1.2 _ nw
    obtain ⟨C,cf,h⟩ := tests _ nw
    have sf := stock _ (tm.2 _ sw).1
    have sg := stock _ (tm.2 _ nw).1
    refine ⟨C,cf,_,_,_,rfl,(tm.2 _ sw).2,(tm.2 _ nw).2,?_⟩
    intro i
    refine (h i).trans (and_congr_right fun di => ?_)
    exact ⟨fun e => ⟨_,_,(sf.2 _ di).2,(sg.2 _ di).2,e⟩,
      fun ⟨x,y,fx,gy,xy⟩ => (map_at sf fx).symm ▸ ((map_at sg gy).symm ▸ xy)⟩)
  obtain ⟨i,di,int⟩ := cc S mm
  obtain ⟨Z,z⟩ := V.relate V.omega A (push T (V.env i))
    (fun r => ∃ t, V.atPair (r 2) (r 0) t ∧ V.atPair t (r 3) (r 1)) (by sets16410)
  change V.Rel V.omega A Z (fun n a => ∃ t, V.atPair T n t ∧ V.atPair t i a) at z
  obtain ⟨zm,zr⟩ := z.map (by
    intro n nw
    have ff := stock _ (tm.2 _ nw).1
    refine ⟨_,(ff.2 _ di).1,⟨_,(tm.2 _ nw).2,(ff.2 _ di).2⟩,?_⟩
    rintro a _ ⟨t,nt,ia⟩
    rw [← map_at tm nt] at ia
    exact (map_at ff ia).symm)
  have ev n (nw : V.mem n V.omega) : V.app Z n = V.app (V.app T n) i := by
    obtain ⟨t,nt,ia⟩ := zr n nw
    rw [← map_at tm nt] at ia
    exact (map_at (stock _ (tm.2 _ nw).1) ia).symm
  apply model_no_membership_descent zm
  intro n nw
  have sw := V.laws.infinity.1.2 _ nw
  obtain ⟨m,f,g,rfl,mf,ng,code⟩ := rows n nw
  obtain ⟨_,x,y,fx,gy,xy⟩ := (code i).mp (int _ nw)
  rw [ev _ sw,ev _ nw]
  rw [← map_at tm mf] at fx
  rw [← map_at tm ng] at gy
  exact (map_at (stock _ (tm.2 _ sw).1) fx).symm ▸
    ((map_at (stock _ (tm.2 _ nw).1) gy).symm ▸ xy)

end IU13B2.Dyadic.InternalTree.Loom
