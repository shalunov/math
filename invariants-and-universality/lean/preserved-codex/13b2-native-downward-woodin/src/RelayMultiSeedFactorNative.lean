import RelayExtenderCoherenceNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

def FactorRepresentative (V : ZFCModel.{0}) (C Y j K r : V.obj) :=
  ∃ D z f S, V.mem D C ∧ V.mem z Y ∧ V.mem z (V.app j D) ∧
    V.atPair K D S ∧ V.mem f S ∧ r = V.ordered (V.ordered D z) f

def multiSeedValue (V : ZFCModel.{0}) (j r u : V.obj) :=
  ∃ D z f b t, b = V.ordered D z ∧ r = V.ordered b f ∧
    V.atPair j f t ∧ V.atPair t z u

/-- The literal factor-map image of the whole multi-seed stock. All
source representations and their equality classes are formed in the
original ZFC interpretation using Separation and actual evaluation.
This does not yet assert that the factor image is elementary. -/
theorem multi_seed_factor_image
    {V : ZFCModel.{0}} {X Y j C I F K A : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (aX : V.mem A X)
    (powD : ∀ D, V.mem D C → V.mem (V.power D) X)
    (stock : SeedTable V X Y j C I F)
    (k : V.Map K C (V.power X))
    (all : ∀ D, V.mem D C → ∀ f, V.mem f (V.app K D) ↔ V.mem f X ∧ V.Map f D A) :
    ∃ R Q U, (∀ r, V.mem r R ↔ FactorRepresentative V C Y j K r) ∧
      V.Map Q R (V.app j A) ∧ V.sub U (V.app j A) ∧ V.Map Q R U ∧
      (∀ u, V.mem u U ↔ ∃ r, V.mem r R ∧ V.atPair Q r u) ∧
      (∀ r u, V.mem r R → (V.atPair Q r u ↔ multiSeedValue V j r u)) := by
  have dx D (dc : V.mem D C) := tx _ (powD _ dc) _ ((V.laws.power_spec _ _).mpr (fun _ a => a))
  obtain ⟨P,prod⟩ := V.cartesian I X
  obtain ⟨R,r⟩ := V.cut P (push C (push Y (push j (V.env K))))
    (fun s => ∃ D z f S B w, V.mem D (s 1) ∧ V.mem z (s 2) ∧ V.atPair (s 3) D B ∧
      V.mem z B ∧ V.atPair (s 4) D S ∧ V.mem f S ∧ w = V.ordered D z ∧ s 0 = V.ordered w f)
    (by sets16410)
  change ∀ t, V.mem t R ↔ V.mem t P ∧ ∃ D z f S B w, V.mem D C ∧ V.mem z Y ∧ V.atPair j D B ∧
    V.mem z B ∧ V.atPair K D S ∧ V.mem f S ∧ w = V.ordered D z ∧ t = V.ordered w f at r
  have rs t : V.mem t R ↔ FactorRepresentative V C Y j K t := by
    constructor
    · intro ht
      obtain ⟨_,D,z,f,S,B,w,dc,zy,jb,zb,ks,fs,rfl,rfl⟩ := (r _).mp ht
      exact ⟨D,z,f,S,dc,zy,(map_at e.1 jb).symm ▸ zb,ks,fs,rfl⟩
    · rintro ⟨D,z,f,S,dc,zy,zj,ks,fs,rfl,rfl⟩
      have ip := stock.1 _ |>.mpr ⟨D,z,dc,zy,zj,rfl⟩
      have fx := ((all D dc f).mp (map_at k ks ▸ fs)).1
      exact (r _).mpr ⟨(prod _).mpr ⟨_,_,ip,fx,rfl⟩,D,z,f,S,_,_,dc,zy,(e.1.2 _ (dx D dc)).2,
        zj,ks,fs,rfl,rfl⟩
  obtain ⟨Q,q⟩ := V.relate R (V.app j A) (V.env j) (fun s => ∃ D z f b t, b = V.ordered D z ∧ s 0 = V.ordered b f ∧
      V.atPair (s 2) f t ∧ V.atPair t z (s 1)) (by sets16410)
  change V.Rel R (V.app j A) Q (multiSeedValue V j) at q
  have m := (q.map (by
    intro t ht
    obtain ⟨D,z,f,S,dc,_,zj,ks,fs,et⟩ := (rs _).mp ht
    obtain ⟨fx,fm⟩ := (all D dc f).mp (map_at k ks ▸ fs)
    obtain ⟨u,ua,zu,uniq⟩ := seed_image_apply e tx ty (dx D dc) fx aX fm zj
    refine ⟨u,ua,⟨D,z,f,_,_,rfl,et,(e.1.2 _ fx).2,zu⟩,?_⟩
    rintro u' _ ⟨D',z',f',_,tick,rfl,re,jf,zu'⟩
    obtain ⟨lf,ff⟩ := ordered_inj (M := V) (et.symm.trans re)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) lf
    subst f'
    exact uniq _ ((map_at e.1 jf).symm ▸ zu'))).1
  obtain ⟨U,u⟩ := V.cut (V.app j A) (V.env Q) (fun s => ∃ r, V.atPair (s 1) r (s 0)) (by sets16410)
  change ∀ x, V.mem x U ↔ V.mem x (V.app j A) ∧ ∃ t, V.atPair Q t x at u
  have ur x : V.mem x U ↔ ∃ t, V.mem t R ∧ V.atPair Q t x := by
    constructor
    · intro xu
      obtain ⟨_,t,hq⟩ := (u _).mp xu
      exact ⟨t,(pair_domain m hq).1,hq⟩
    · rintro ⟨t,_,h⟩
      exact (u _).mpr ⟨(pair_domain m h).2,t,h⟩
  have acts : V.Map Q R U := ⟨m.1,fun t ht =>
    ⟨(ur _).mpr ⟨t,ht,(m.2 _ ht).2⟩,(m.2 _ ht).2⟩⟩
  refine ⟨R,Q,U,rs,m,fun x h => ((u _).mp h).1,acts,ur,?_⟩
  intro t x ht
  constructor
  · intro h
    exact (q.2 _ _ ht (pair_domain m h).2).mp h
  · intro h
    obtain ⟨D,z,f,S,dc,_,zj,ks,fs,et⟩ := (rs _).mp ht
    obtain ⟨fx,fm⟩ := (all D dc f).mp (map_at k ks ▸ fs)
    obtain ⟨u,ua,_,uniq⟩ := seed_image_apply e tx ty (dx D dc) fx aX fm zj
    obtain ⟨D',z',f',_,tick,rfl,re,jf,zu'⟩ := h
    obtain ⟨lf,ff⟩ := ordered_inj (M := V) (et.symm.trans re)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) lf
    subst f'
    have ee := uniq _ ((map_at e.1 jf).symm ▸ zu')
    exact (q.2 _ _ ht (ee.symm ▸ ua)).mpr ⟨D,z,f,_,tick,rfl,re,jf,zu'⟩

end IU13B2.Dyadic.InternalTree.Loom
