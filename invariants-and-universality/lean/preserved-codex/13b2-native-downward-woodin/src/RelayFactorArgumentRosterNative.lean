import RelayAllSeedAmalgamNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

def ParseSeedRep (V : ZFCModel.{0}) (G ell r n z f : V.obj) :=
  ∃ D b, V.atPair G n D ∧ SupportMap V z n ell ∧
    b = V.ordered D z ∧ r = V.ordered b f

theorem ParseSeedRep.unique {G ell r n z f n' z' f' : V.obj}
    (a : ParseSeedRep V G ell r n z f) (b : ParseSeedRep V G ell r n' z' f') :
    n = n' ∧ z = z' ∧ f = f' := by
  obtain ⟨D,_,_,xm,rfl,eq⟩ := a
  obtain ⟨E,_,_,ym,rfl,eq'⟩ := b
  obtain ⟨left,rfl⟩ := ordered_inj (M := V) (eq.symm.trans eq')
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) left
  have xm := supportMap_iff.mp xm
  have ym := supportMap_iff.mp ym
  have nn : n = n' := V.laws.ext _ _ fun i =>
    ⟨fun ni => (pair_domain ym (xm.2 _ ni).2).1,
      fun ni => (pair_domain xm (ym.2 _ ni).2).1⟩
  exact ⟨nn,rfl,rfl⟩

/-- Actual internally coded coordinate representatives for an entire
model-natural tuple of factor points. It selects from the genuine
surjective factor map and reads the actual three fields, with no
coordinate-by-coordinate external choice. -/
theorem internal_factor_arguments
    {n U R Q s G ell X Y A : V.obj}
    (sm : V.Map s n U) (_qm : V.Map Q R U)
    (onto : ∀ u, V.mem u U → ∃ r, V.mem r R ∧ V.atPair Q r u)
    (g : ∃ W, V.Map G V.omega W)
    (parse : ∀ r, V.mem r R → CutoffRepresentative V G ell r)
    (inScope : ∀ r n z f, V.mem r R → ParseSeedRep V G ell r n z f →
      V.mem z Y ∧ V.mem f X ∧ V.Map f (V.app G n) A) :
    ∃ Rep Len Seeds Names, V.Map Rep n R ∧ V.Map Len n V.omega ∧
      V.Map Seeds n Y ∧ V.Map Names n X ∧
      ∀ i, V.mem i n →
        V.atPair Q (V.app Rep i) (V.app s i) ∧
        ParseSeedRep V G ell (V.app Rep i) (V.app Len i) (V.app Seeds i) (V.app Names i) ∧
        V.Map (V.app Names i) (V.app G (V.app Len i)) A := by
  obtain ⟨W,gg⟩ := g
  obtain ⟨B,b⟩ := V.relate n R (push s (V.env Q))
    (fun p => ∃ u, V.atPair (p 2) (p 0) u ∧ V.atPair (p 3) (p 1) u) (by sets16410)
  change V.Rel n R B (fun i r => ∃ u, V.atPair s i u ∧ V.atPair Q r u) at b
  obtain ⟨T,m,read⟩ := select b (by
    intro i ii
    have read := sm.2 _ ii
    obtain ⟨r,rr,rq⟩ := onto _ read.1
    exact ⟨r,rr,_,read.2,rq⟩)
  have row i (hi : V.mem i n) : ∃ l z f, ParseSeedRep V G ell (V.app T i) l z f := by
    obtain ⟨l,D,z,f,b,atG,sz,bb,xx⟩ := parse _ (m.2 _ hi).1
    exact ⟨l,z,f,D,b,atG,sz,bb,xx⟩
  obtain ⟨L,l⟩ := V.relate n V.omega (push T (push G (V.env ell)))
    (fun q => ∃ r z f D b, V.atPair (q 2) (q 0) r ∧ V.atPair (q 3) (q 1) D ∧
      SupportMap V z (q 1) (q 4) ∧ b = V.ordered D z ∧ r = V.ordered b f)
    (by unfold SupportMap; sets16410)
  change V.Rel n V.omega L (fun i j => ∃ r z f D b, V.atPair T i r ∧ V.atPair G j D ∧
     SupportMap V z j ell ∧ b = V.ordered D z ∧ r = V.ordered b f) at l
  obtain ⟨ml,rl⟩ := l.map (by
    intro i hi
    obtain ⟨j,z,f,D,b,gd,sz,be,re⟩ := row _ hi
    refine ⟨j,(pair_domain gg gd).1,⟨_,z,f,D,b,(m.2 _ hi).2,gd,sz,be,re⟩,?_⟩
    rintro j' _ ⟨r,z',f',D',b',tr,gd',sz',be',re'⟩
    have er := map_at m tr
    rw [← er] at re'
    exact (ParseSeedRep.unique (⟨D',b',gd',sz',be',re'⟩ :
      ParseSeedRep V G ell (V.app T i) j' z' f') ⟨D,b,gd,sz,be,re⟩).1)
  have rows i (hi : V.mem i n) : ∃ z f, ParseSeedRep V G ell (V.app T i) (V.app L i) z f := by
    obtain ⟨r,z,f,D,b,tr,gd,sz,be,re⟩ := rl _ hi
    have er := map_at m tr
    rw [← er] at re
    exact ⟨z,f,D,b,gd,sz,be,re⟩
  obtain ⟨S,rS⟩ := V.relate n Y (push T (push L (push G (V.env ell))))
    (fun q => ∃ r j f D b, V.atPair (q 2) (q 0) r ∧ V.atPair (q 3) (q 0) j ∧
      V.atPair (q 4) j D ∧ SupportMap V (q 1) j (q 5) ∧ b = V.ordered D (q 1) ∧
      r = V.ordered b f) (by unfold SupportMap; sets16410)
  change V.Rel n Y S (fun i z => ∃ r j f D b, V.atPair T i r ∧ V.atPair L i j ∧
     V.atPair G j D ∧ SupportMap V z j ell ∧ b = V.ordered D z ∧ r = V.ordered b f) at rS
  obtain ⟨mS,pS⟩ := rS.map (by
    intro i hi
    obtain ⟨z,f,D,b,gd,sz,be,re⟩ := rows _ hi
    have zv := (inScope _ _ _ _ (m.2 _ hi).1 ⟨D,b,gd,sz,be,re⟩).1
    refine ⟨z,zv,⟨_,_,f,D,b,(m.2 _ hi).2,(ml.2 _ hi).2,gd,sz,be,re⟩,?_⟩
    rintro z' _ ⟨r,j,f',D',b',tr,lj,gd',sz',be',re'⟩
    have tre := map_at m tr
    have le := map_at ml lj
    rw [← tre] at re'
    rw [← le] at gd' sz'
    exact (ParseSeedRep.unique (⟨D',b',gd',sz',be',re'⟩ : ParseSeedRep V G ell _ _ z' f')
      (⟨D,b,gd,sz,be,re⟩ : ParseSeedRep V G ell _ _ z f)).2.1)
  have fields (i : V.obj) (hi : V.mem i n) : ∃ f, ParseSeedRep V G ell (V.app T i) (V.app L i) (V.app S i) f := by
    obtain ⟨r,j,f,D,b,tr,lj,gd,zs,eb,er⟩ := pS i hi
    have re := map_at m tr
    have le := map_at ml lj
    rw [← re] at er
    rw [← le] at gd zs
    exact ⟨f,D,b,gd,zs,eb,er⟩
  obtain ⟨N,rN⟩ := V.relate n X (push T (push L (push S (push G (V.env ell)))))
    (fun q => ∃ r j z D b, V.atPair (q 2) (q 0) r ∧ V.atPair (q 3) (q 0) j ∧
      V.atPair (q 4) (q 0) z ∧ V.atPair (q 5) j D ∧ SupportMap V z j (q 6) ∧
      b = V.ordered D z ∧ r = V.ordered b (q 1)) (by unfold SupportMap; sets16410)
  change V.Rel n X N (fun i f => ∃ r j z D b, V.atPair T i r ∧ V.atPair L i j ∧
     V.atPair S i z ∧ V.atPair G j D ∧ SupportMap V z j ell ∧
     b = V.ordered D z ∧ r = V.ordered b f) at rN
  obtain ⟨mN,pN⟩ := rN.map (by
    intro i hi
    obtain ⟨f,D,b,gd,sz,be,re⟩ := fields _ hi
    have fv := (inScope _ _ _ _ (m.2 _ hi).1 ⟨D,b,gd,sz,be,re⟩).2.1
    refine ⟨f,fv,⟨_,_,_,D,b,(m.2 _ hi).2,(ml.2 _ hi).2,(mS.2 _ hi).2,gd,sz,be,re⟩,?_⟩
    rintro f' _ ⟨r,j,z,D',b',tr,lj,sz₀,gd',sz',be',re'⟩
    have tre := map_at m tr
    have le := map_at ml lj
    have se := map_at mS sz₀
    rw [← tre] at re'
    rw [← le] at gd' sz'
    rw [← se] at be' sz'
    exact (ParseSeedRep.unique (⟨D',b',gd',sz',be',re'⟩ : ParseSeedRep V G ell _ _ _ f')
      (⟨D,b,gd,sz,be,re⟩ : ParseSeedRep V G ell _ _ _ f)).2.2)
  refine ⟨T,L,S,N,m,ml,mS,mN,?_⟩
  intro i hi
  obtain ⟨r,j,z,D,b,tr,lj,sz₀,gd,sz,be,er⟩ := pN _ hi
  have re := map_at m tr
  have le := map_at ml lj
  have se := map_at mS sz₀
  rw [← re] at er
  rw [← le] at gd sz
  rw [← se] at be sz
  have pr : ParseSeedRep V G ell (V.app T i) (V.app L i) (V.app S i) (V.app N i) :=
    ⟨D,b,gd,sz,be,er⟩
  obtain ⟨u,su,qu⟩ := read _ hi
  exact ⟨(map_at sm su).symm ▸ qu,pr,(inScope _ _ _ _ (m.2 _ hi).1 pr).2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
