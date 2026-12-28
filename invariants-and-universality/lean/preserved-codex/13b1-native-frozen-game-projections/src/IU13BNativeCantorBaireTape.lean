import IU13BNativeBorelClosedProjection
import IU13BSkipFour

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

variable {M : ZFCModel.{0}}

def PairAt (M : ZFCModel.{0}) (q c n a b : M.obj) :=
  ∃ u v, u = M.ordered a b ∧ M.atPair c n v ∧ M.atPair q u v

def TapeRead (M : ZFCModel.{0}) (q c n b : M.obj) :=
  (∃ a, PairAt M q c n a b) ∨ (¬∃ a k, PairAt M q c n a k) ∧ b = M.empty

def Tape (M : ZFCModel.{0}) (q c w b : M.obj) :=
  real M w ∧ M.Map b M.omega M.omega ∧
  (∀ n, M.mem n M.omega → (M.mem n w ↔ ∃ k, PairAt M q c n M.one k)) ∧
  ∀ n, M.mem n M.omega → TapeRead M q c n (M.app b n)

variable {q c d w b n a k x y : M.obj}

private theorem pair_unique (p : Pairing M q) (cm : M.Map c M.omega M.omega)
    (u : PairAt M q c n a k) (v : PairAt M q c n x y) : a = x ∧ k = y := by
  obtain ⟨P,_,pm,pi⟩ := p
  obtain ⟨_,l,rfl,cu,qu⟩ := u
  obtain ⟨_,r,rfl,cv,qv⟩ := v
  have e := (map_at cm cu).symm.trans (map_at cm cv)
  exact ordered_inj (M := M) (pi _ _ (pair_domain pm qu).1 (pair_domain pm qv).1
    ((map_at pm qu).trans (e.trans (map_at pm qv).symm)))

private theorem pair_input (p : Pairing M q) (h : PairAt M q c n a k) :
    M.mem k M.omega := by
  obtain ⟨P,pp,pm,_⟩ := p
  obtain ⟨_,_,rfl,_,e⟩ := h
  obtain ⟨i,j,_,jw,g⟩ := (pp _).mp (pair_domain pm e).1
  exact ((ordered_inj (M := M) g).2).symm ▸ jw

private theorem read_unique (p : Pairing M q) (cm : M.Map c M.omega M.omega)
    (r : TapeRead M q c n x) (s : TapeRead M q c n y) : x = y := by
  rcases r with ⟨a,g⟩|⟨no,xe⟩ <;> rcases s with ⟨d,h⟩|⟨n',ye⟩
  · exact (pair_unique p cm g h).2
  · exact (n' ⟨_,_,g⟩).elim
  · exact (no ⟨_,_,h⟩).elim
  · exact xe.trans ye.symm

/-- Every original model Baire sequence has a total decoded Cantor
track and a total decoded Baire track; invalid numbers have a fixed
default. Both decoders use only the same coordinate. -/
theorem tape_decode (p : Pairing M q) (cm : M.Map c M.omega M.omega) :
    ∃ w b, Tape M q c w b := by
  obtain ⟨w,wr⟩ := M.cut M.omega (push q (push c (M.env M.one)))
    (fun s => ∃ k, PairAt M (s 1) (s 2) (s 0) (s 3) k)
    (by unfold PairAt; sets16410)
  change ∀ n, M.mem n w ↔ M.mem n M.omega ∧ ∃ k, PairAt M q c n M.one k at wr
  obtain ⟨b,br⟩ := M.relate M.omega M.omega (push q (push c (M.env M.empty)))
    (fun s => (∃ a, PairAt M (s 2) (s 3) (s 0) a (s 1)) ∨
      (¬∃ a k, PairAt M (s 2) (s 3) (s 0) a k) ∧ s 1 = s 4)
    (by unfold PairAt; sets16410)
  change M.Rel M.omega M.omega b (TapeRead M q c) at br
  obtain ⟨bm,read⟩ := br.map (fun n _ => by
    have ex : ∃ k, M.mem k M.omega ∧ TapeRead M q c n k := by
      by_cases good : ∃ a k, PairAt M q c n a k
      · obtain ⟨a,k,h⟩ := good
        exact ⟨k,pair_input p h,.inl ⟨a,h⟩⟩
      · exact ⟨_,M.laws.infinity.1.1,.inr ⟨good,rfl⟩⟩
    obtain ⟨k,kw,kr⟩ := ex
    exact ⟨k,kw,kr,fun _ _ x => read_unique p cm x kr⟩)
  exact ⟨w,b,(M.laws.power_spec _ _).mpr (fun _ h => ((wr _).mp h).1),bm,
    fun _ n => (wr _).trans (and_iff_right n),read⟩

/-- Any supplied original real and original Baire path are encoded into
one original internally produced Baire path, with no new real assumed. -/
theorem tape_encode (p : Pairing M q) (wr : real M w) (bm : M.Map b M.omega M.omega) :
    ∃ c, M.Map c M.omega M.omega ∧ Tape M q c w b := by
  classical
  obtain ⟨P,pp,pm,pi⟩ := p
  obtain ⟨c,r⟩ := M.relate M.omega M.omega (push q (push w (push b (push M.one (M.env M.empty)))))
    (fun s => ∃ a k v, (a = s 5 ∧ M.mem (s 0) (s 3) ∨ a = s 6 ∧ ¬ M.mem (s 0) (s 3)) ∧
      M.atPair (s 4) (s 0) k ∧ v = M.ordered a k ∧ M.atPair (s 2) v (s 1))
    (by sets16410)
  let tag := fun j : M.obj => if M.mem j w then M.one else M.empty
  have tcode (n a : M.obj) :
      (a = M.one ∧ M.mem n w ∨ a = M.empty ∧ ¬ M.mem n w) ↔ a = tag n := by
    by_cases h : M.mem n w <;> simp [tag,h]
  change M.Rel M.omega M.omega c
    (fun n u => ∃ a k v, (a = M.one ∧ M.mem n w ∨ a = M.empty ∧ ¬M.mem n w) ∧
      M.atPair b n k ∧ v = M.ordered a k ∧ M.atPair q v u) at r
  have e (n u : M.obj) (nn : M.mem n M.omega) (un : M.mem u M.omega) :
      M.atPair c n u ↔ M.atPair q (M.ordered (tag n) (M.app b n)) u := by
    refine (r.2 _ _ nn un).trans ⟨?_,?_⟩
    · rintro ⟨a,k,_,z,e,rfl,h⟩
      rw [(tcode _ _).mp z,← map_at bm e] at h
      exact h
    · exact fun h => ⟨_,_,_,(tcode _ _).mpr rfl,(bm.2 _ nn).2,rfl,h⟩
  have tm (n : M.obj) : M.mem (tag n) M.omega := by
    by_cases h : M.mem n w
    · have one : M.mem M.one M.omega := M.laws.infinity.1.2 _ M.laws.infinity.1.1
      simpa only [tag,ite_eq_left h] using one
    · simpa only [tag,ite_eq_right h] using M.laws.infinity.1.1
  obtain ⟨cm,_⟩ := r.map (fun n nn => by
    let k := M.ordered (tag n) (M.app b n)
    have d : M.mem k P := (pp _).mpr ⟨_,_,tm _,(bm.2 _ nn).1,rfl⟩
    have m := pm.2 _ d
    have hit := (r.2 _ _ nn m.1).mp ((e _ _ nn m.1).mpr m.2)
    exact ⟨M.app q k,m.1,hit,fun u un h =>
      (map_at pm ((e _ _ nn un).mp ((r.2 _ _ nn un).mpr h))).symm⟩)
  have packed (n : M.obj) (nn : M.mem n M.omega) : PairAt M q c n (tag n) (M.app b n) := by
    have cu := cm.2 _ nn
    exact ⟨_,_,rfl,cu.2,(e _ _ nn cu.1).mp cu.2⟩
  refine ⟨c,cm,wr,bm,?_ ,fun n nn => .inl ⟨_,packed _ nn⟩⟩
  intro n nn
  by_cases h : M.mem n w
  · exact ⟨fun _ => ⟨_,by simpa [tag,h] using packed _ nn⟩,fun _ => h⟩
  exact iff_of_false h (fun ⟨k,pair⟩ =>
    M.succ_ne _ ((pair_unique ⟨P,pp,pm,pi⟩ cm pair (packed _ nn)).1.trans (by simp [tag,h])))

/-- The combined witness preserves both original decoded prefixes
at the literal same internal length. -/
theorem tape_prefix (p : Pairing M q)
    (cm : M.Map c M.omega M.omega) (dm : M.Map d M.omega M.omega)
    {w' b' m : M.obj} (mw : M.mem m M.omega)
    (l : Tape M q c w b) (r : Tape M q d w' b') (near : extendsAt M m c d) :
    same M m w w' ∧ extendsAt M m b b' := by
  have conv {n : M.obj} (nn : M.mem n m) (a k : M.obj) :
      PairAt M q c n a k ↔ PairAt M q d n a k := by
    have nw := M.omega_ord.1 _ mw _ nn
    constructor
    · rintro ⟨u,v,e,cv,qv⟩
      have h := (near _ nn).symm.trans (map_at cm cv)
      exact ⟨u,v,e,h ▸ (dm.2 _ nw).2,qv⟩
    · rintro ⟨u,v,e,dv,qv⟩
      have h := (near _ nn).trans (map_at dm dv)
      exact ⟨u,v,e,h ▸ (cm.2 _ nw).2,qv⟩
  constructor
  · intro n nn
    have nw := M.omega_ord.1 _ mw _ nn
    exact (l.2.2.1 _ nw).trans ((exists_congr fun _ => conv nn _ _).trans (r.2.2.1 _ nw).symm)
  · intro n nn
    have nw := M.omega_ord.1 _ mw _ nn
    have e (k : M.obj) : TapeRead M q c n k ↔ TapeRead M q d n k :=
      or_congr (exists_congr fun a => conv nn a k)
        (and_congr_left fun _ => not_congr (exists_congr fun a => exists_congr fun j => conv nn a j))
    exact read_unique p dm ((e _).mp (l.2.2.2 _ nw)) (r.2.2.2 _ nw)

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
