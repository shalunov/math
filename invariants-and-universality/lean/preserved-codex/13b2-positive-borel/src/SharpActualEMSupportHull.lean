import SharpActualEMRowComposition
import SharpActualEMHull

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- The mounted words exhaust *all* internal assignments into the exact
seed.  In the reverse direction a single internal Choice graph names
each coordinate. Different names may denote the same seed element. -/
theorem sharp_actual_em_seed_assignments {U B Fixed Key H α Words E : V.obj}
    (fu : V.sub Fixed U) (hm : V.Map H B U)
    (key : ∀ z, V.mem z Key ↔ (∃ i, V.mem i B ∧ z = V.ordered V.empty i) ∨
      (∃ x, V.mem x Fixed ∧ z = V.ordered (V.succ V.empty) x))
    (words : ∀ w, V.mem w Words ↔ V.Map w V.omega Key)
    (stock : ∀ a, V.mem a E → V.Map a V.omega U)
    (am : V.Map α Words E)
    (mov : ∀ w n i, V.mem w Words → V.mem n V.omega → V.mem i B →
      V.atPair w n (V.ordered V.empty i) → V.app (V.app α w) n = V.app H i)
    (fix : ∀ w n x, V.mem w Words → V.mem n V.omega → V.mem x Fixed →
      V.atPair w n (V.ordered (V.succ V.empty) x) → V.app (V.app α w) n = x) :
    ∃ Z, V.sub Z U ∧
      (∀ x, V.mem x Z ↔ V.mem x Fixed ∨ ∃ i, V.mem i B ∧ V.app H i = x) ∧
      ∀ a, V.Map a V.omega Z ↔ ∃ w, V.mem w Words ∧ V.app α w = a := by
  obtain ⟨Z,zr⟩ := V.cut U (push Fixed (V.env H))
    (fun u => V.mem (u 0) (u 1) ∨ ∃ i, V.atPair (u 2) i (u 0)) (by int16410)
  change ∀ x, V.mem x Z ↔ V.mem x U ∧ (V.mem x Fixed ∨ ∃ i, V.atPair H i x) at zr
  have seed (x : V.obj) : V.mem x Z ↔ V.mem x Fixed ∨ ∃ i, V.mem i B ∧ V.app H i = x := by
    refine (zr _).trans ?_
    constructor
    · rintro ⟨_,xf|⟨i,ix⟩⟩
      · exact .inl xf
      · exact .inr ⟨i,(pair_domain hm ix).1,map_at hm ix⟩
    · rintro (xf|⟨i,ib,rfl⟩)
      · exact ⟨fu _ xf,.inl xf⟩
      · exact ⟨(hm.2 _ ib).1,.inr ⟨i,(hm.2 _ ib).2⟩⟩
  refine ⟨Z,fun x xz => ((zr _).mp xz).1,seed,fun a => ?_⟩
  constructor
  · intro ma
    obtain ⟨J,jr⟩ := V.relate V.omega Key
      (push a (push Fixed (push B (push H (push V.empty (V.env (V.succ V.empty)))))))
      (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧
        ((V.mem y (s 3) ∧ s 1 = V.ordered (s 7) y) ∨
          ∃ i, V.mem i (s 4) ∧ s 1 = V.ordered (s 6) i ∧ V.atPair (s 5) i y))
      (by int16410)
    change V.Rel V.omega Key J (fun n q => ∃ y, V.atPair a n y ∧
      ((V.mem y Fixed ∧ q = V.ordered (V.succ V.empty) y) ∨
        ∃ i, V.mem i B ∧ q = V.ordered V.empty i ∧ V.atPair H i y)) at jr
    obtain ⟨w,mw,wr⟩ := select jr (fun n nn => by
      obtain ⟨nz,ny⟩ := ma.2 n nn
      rcases (seed _).mp nz with nf|⟨i,ib,e⟩
      · exact ⟨_,(key _).mpr (.inr ⟨_,nf,rfl⟩),_,ny,.inl ⟨nf,rfl⟩⟩
      · exact ⟨_,(key _).mpr (.inl ⟨i,ib,rfl⟩),_,ny,.inr ⟨i,ib,rfl,e ▸ (hm.2 _ ib).2⟩⟩)
    have ww := (words _).mpr mw
    have wa := stock _ (am.2 _ ww).1
    have eq (n : V.obj) (nn : V.mem n V.omega) : V.app (V.app α w) n = V.app a n := by
      obtain ⟨y,ny,⟨yf,e⟩|⟨i,ib,e,iy⟩⟩ := wr _ nn
      · exact (fix _ _ _ ww nn yf (e ▸ (mw.2 _ nn).2)).trans (map_at ma ny).symm
      · exact (mov _ _ _ ww nn ib (e ▸ (mw.2 _ nn).2)).trans
          ((map_at hm iy).trans (map_at ma ny).symm)
    refine ⟨w,ww,V.laws.ext _ _ fun p => ?_⟩
    constructor
    · intro hp
      obtain ⟨n,nn,rfl⟩ := wa.1 _ hp
      rw [eq _ nn]
      exact (ma.2 _ nn).2
    · intro hp
      obtain ⟨n,nn,rfl⟩ := ma.1 _ hp
      rw [← eq _ nn]
      exact (wa.2 _ nn).2
  · rintro ⟨w,ww,rfl⟩
    have wa := stock _ (am.2 _ ww).1
    refine ⟨wa.1,fun n nn => ⟨(seed _).mpr ?_,(wa.2 _ nn).2⟩⟩
    obtain ⟨nk,wn⟩ := ((words _).mp ww).2 n nn
    rcases (key _).mp nk with ⟨i,ib,e⟩|⟨x,xf,e⟩
    · exact .inr ⟨i,ib,(mov _ _ _ ww nn ib (e ▸ wn)).symm⟩
    · exact .inl ((fix _ _ _ ww nn xf (e ▸ wn)).symm ▸ xf)

/-- Compute the first selector image of the precise seed.  The image is
simultaneous for all internal codes and is contained in the least hull
closed under both of the given partial selector graphs. -/
theorem sharp_actual_em_selector_seed_image
    {U B Fixed Key H α Words E Codes Terms D F D' F' : V.obj}
    (fu : V.sub Fixed U) (hm : V.Map H B U)
    (key : ∀ z, V.mem z Key ↔ (∃ i, V.mem i B ∧ z = V.ordered V.empty i) ∨
      (∃ x, V.mem x Fixed ∧ z = V.ordered (V.succ V.empty) x))
    (words : ∀ w, V.mem w Words ↔ V.Map w V.omega Key)
    (stock : ∀ a, V.mem a E → V.Map a V.omega U)
    (am : V.Map α Words E)
    (mov : ∀ w n i, V.mem w Words → V.mem n V.omega → V.mem i B →
      V.atPair w n (V.ordered V.empty i) → V.app (V.app α w) n = V.app H i)
    (fix : ∀ w n x, V.mem w Words → V.mem n V.omega → V.mem x Fixed →
      V.atPair w n (V.ordered (V.succ V.empty) x) → V.app (V.app α w) n = x)
    (terms : V.Product Codes Words Terms) (fm : V.Map F D U) (fm' : V.Map F' D' U) :
    ∃ Z K L W,
      (∀ x, V.mem x Z ↔ V.mem x Fixed ∨ ∃ i, V.mem i B ∧ V.app H i = x) ∧
      V.sub Z K ∧ V.sub K U ∧ sharpEMSelectorClosed V D F K ∧ sharpEMSelectorClosed V D' F' K ∧
      (∀ Y, V.sub Z Y → sharpEMSelectorClosed V D F Y → sharpEMSelectorClosed V D' F' Y →
        V.sub K Y) ∧
      V.Map W L K ∧ V.sub L Terms ∧
      (∀ c w, V.mem c Codes → V.mem w Words →
        (V.mem (V.ordered c w) L ↔ V.mem (V.ordered c (V.app α w)) D)) ∧
      (∀ c w x, V.mem c Codes → V.mem w Words →
        (V.atPair W (V.ordered c w) x ↔ V.atPair F (V.ordered c (V.app α w)) x)) ∧
      ∀ c x, V.mem c Codes →
        ((∃ w, V.mem w Words ∧ V.atPair W (V.ordered c w) x) ↔
          ∃ a, V.Map a V.omega Z ∧ V.atPair F (V.ordered c a) x) := by
  obtain ⟨Z,zu,seed,assign⟩ := sharp_actual_em_seed_assignments fu hm key words stock am mov fix
  obtain ⟨K,zk,ku,cl,cl',least⟩ := sharp_actual_em_least_hull_pair zu fm fm'
  obtain ⟨L,W,wm,sub,field,read⟩ := sharp_actual_em_compose_rows terms am fm
  have wk : V.Map W L K := by
    refine ⟨wm.1,fun t tl => ⟨?_,(wm.2 _ tl).2⟩⟩
    obtain ⟨c,w,cc,ww,rfl⟩ := (terms _).mp (sub _ tl)
    have az := (assign _).mpr ⟨w,ww,rfl⟩
    have ak : V.Map (V.app α w) V.omega K :=
      ⟨az.1,fun n nn => ⟨zk _ (az.2 _ nn).1,(az.2 _ nn).2⟩⟩
    have fx := (read _ _ _ cc ww).mp (wm.2 _ tl).2
    rw [← map_at fm fx]
    exact cl _ _ ak ((field _ _ cc ww).mp tl)
  refine ⟨Z,K,L,W,seed,zk,ku,cl,cl',least,wk,sub,field,read,?_⟩
  intro c x cc
  constructor
  · rintro ⟨w,ww,wx⟩
    exact ⟨_,(assign _).mpr ⟨w,ww,rfl⟩,(read _ _ _ cc ww).mp wx⟩
  · rintro ⟨a,az,ax⟩
    obtain ⟨w,ww,rfl⟩ := (assign _).mp az
    exact ⟨w,ww,(read _ _ _ cc ww).mpr ax⟩

end IU13B2.Dyadic.InternalTree.Loom
