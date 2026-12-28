import IU13BNativeMSOrdinalFactorBank
import IU13BNativeMSPackedOrdinalBank

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

def NativeFactorEdgeRead (M : ZFCModel.{0}) (Lo Hi BX H P i c : M.obj) : Prop :=
  ∃ a b X' r l u F F' T T' L L' t t',
    M.atPair Lo i a ∧ M.atPair Hi i b ∧ M.atPair BX b X' ∧
    M.atPair H a l ∧ M.atPair H b u ∧ M.atPair P i r ∧
    t = M.ordered T L ∧ t' = M.ordered T' L' ∧
    l = M.ordered F t ∧ u = M.ordered F' t' ∧ NativeFactorArguments M c X' T T' L L' r

/-- Read arguments from the actual old stage and projection maps and
collect them on the actual edge set. No prepared tuple map is required. -/
theorem native_factor_edge_codes {α I S Lo Hi BX H P D W V R : M.obj}
    (lo : M.Map Lo I S) (hi : M.Map Hi I S)
    (bx : M.Map BX S D) (hm : M.Map H S W) (pm : M.Map P I V)
    (havePack : ∀ a, M.mem a S → NativeOrdinalPowerPack M (M.app BX a) (M.app R a) α (M.app H a)) :
    ∃ Q C, M.Map C I Q ∧
      ∀ i, M.mem i I → NativeFactorEdgeRead M Lo Hi BX H P i (M.app C i) := by
  let p := fun s : Nat → M.obj => NativeFactorEdgeRead M (s 2) (s 3) (s 4) (s 5) (s 6) (s 1) (s 0)
  obtain ⟨φ,sem⟩ : M.D p := by
    unfold p NativeFactorEdgeRead NativeFactorArguments
    sets16410
  let env := push Lo (push Hi (push BX (push H (M.env P))))
  have ex i (ii : M.mem i I) : ∃ c, NativeFactorEdgeRead M Lo Hi BX H P i c := by
    have a := (lo.2 _ ii).1
    have b := (hi.2 _ ii).1
    obtain ⟨F,T,L,_,rfl,l,_⟩ := havePack _ a
    obtain ⟨F',T',L',_,rfl,h,_⟩ := havePack _ b
    let c := M.ordered (M.app BX (M.app Hi i))
      (M.ordered T (M.ordered T' (M.ordered L (M.ordered L' (M.app P i)))))
    exact ⟨c,_,_,_,_,_,_,F,F',T,T',L,L',_,_,
      (lo.2 _ ii).2,(hi.2 _ ii).2,(bx.2 _ b).2,(hm.2 _ a).2,(hm.2 _ b).2,(pm.2 _ ii).2,
      rfl,rfl,l,h,_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩
  have uniq {i c c' : M.obj} (a : NativeFactorEdgeRead M Lo Hi BX H P i c)
      (b : NativeFactorEdgeRead M Lo Hi BX H P i c') : c = c' := by
    obtain ⟨x,y,B,r,l,h,F,F',T,T',L,L',_,_,lx,hy,bb,ll,hh,pp,rfl,rfl,lex,hex,aa⟩ := a
    obtain ⟨s,t,C,q,u,v,J,J',I,I',K,K',_,_,ls,ht,cb,uu,vv,pq,rfl,rfl,uex,vex,bb'⟩ := b
    have au := (map_at lo lx).symm.trans (map_at lo ls)
    have bu := (map_at hi hy).symm.trans (map_at hi ht)
    subst s
    subst t
    have bc := (map_at bx bb).symm.trans (map_at bx cb)
    have rp := (map_at pm pp).symm.trans (map_at pm pq)
    subst C
    subst q
    have lu := (map_at hm ll).symm.trans (map_at hm uu)
    have hv := (map_at hm hh).symm.trans (map_at hm vv)
    have Lx := (ordered_inj (M := M) (lex.symm.trans (lu.trans uex))).2
    have Hx := (ordered_inj (M := M) (hex.symm.trans (hv.trans vex))).2
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) Lx
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) Hx
    obtain ⟨_,_,_,_,ca,rfl,rfl,rfl,rfl⟩ := aa
    obtain ⟨_,_,_,_,cb,rfl,rfl,rfl,rfl⟩ := bb'
    exact ca.trans cb.symm
  have forms i c :
      φ.holds M.mem (push c (push i env)) ↔ NativeFactorEdgeRead M Lo Hi BX H P i c := sem _
  obtain ⟨Q,q⟩ := M.laws.replacement φ env I (by
    intro i ii
    obtain ⟨c,cr⟩ := ex i ii
    exact ⟨c,(forms _ _).mpr cr,fun d rd => uniq ((forms _ _).mp rd) cr⟩)
  obtain ⟨C,r⟩ := M.relate I Q env
    (fun s => NativeFactorEdgeRead M (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by unfold NativeFactorEdgeRead NativeFactorArguments; sets16410)
  change M.Rel I Q C (NativeFactorEdgeRead M Lo Hi BX H P) at r
  obtain ⟨cm,cr⟩ := r.map (by
    intro i ii
    obtain ⟨c,rc⟩ := ex i ii
    exact ⟨c,(q _).mpr ⟨_,ii,(forms _ _).mpr rc⟩,rc,fun d _ rd => uniq rd rc⟩)
  exact ⟨Q,C,cm,cr⟩

/-- Original indexed projection edge factors from the already prepared
sorted-label measures and their actual ordinal powers. Both the edge
argument map and factor map are formed by internal replacement. -/
theorem native_ordinal_factors_of_stage_maps {α I S Lo Hi BX MU H P D U W V : M.obj}
    (lo : M.Map Lo I S) (hi : M.Map Hi I S)
    (bx : M.Map BX S D) (_mu : M.Map MU S U) (hm : M.Map H S W) (pm : M.Map P I V)
    (havePack : ∀ a, M.mem a S → NativeOrdinalPowerPack M (M.app BX a) (M.app MU a) α (M.app H a))
    (fil : ∀ a, M.mem a S → PowerFilter M (M.app BX a) (M.app MU a))
    (sc : ∀ a, M.mem a S → ∀ X, M.mem X (M.app MU a) → M.sub X (M.app BX a))
    (proj : ∀ i, M.mem i I →
      M.Map (M.app P i) (M.app BX (M.app Hi i)) (M.app BX (M.app Lo i)) ∧
      MeasuresBy M (M.app BX (M.app Hi i)) (M.app BX (M.app Lo i))
        (M.app MU (M.app Hi i)) (M.app MU (M.app Lo i)) (M.app P i)) :
    ∃ Q C V' J, M.Map C I Q ∧ M.Map J I V' ∧ ∀ i, M.mem i I →
      NativeFactorEdgeRead M Lo Hi BX H P i (M.app C i) ∧
      NativeIndexedOrdinalFactor M (M.app C i) (M.app J i) := by
  obtain ⟨Q,C,cm,cr⟩ := native_factor_edge_codes lo hi bx hm pm havePack
  have available i (ii : M.mem i I) : NativeOrdinalFactorAvailable M α (M.app C i) := by
    obtain ⟨a,b,Y,r,l,u,F,F',T,T',L,L',_,_,ai,bi,yb,la,ub,pi,rfl,rfl,e₁,e₂,f⟩ := cr i ii
    have aS := (pair_domain lo ai).2
    have bS := (pair_domain hi bi).2
    have lH := (map_at hm la).trans e₁
    have uH := (map_at hm ub).trans e₂
    have pyr : M.app P i = r := map_at pm pi
    have yr : M.app BX b = Y := map_at bx yb
    have pa := havePack a aS
    have pb := havePack b bS
    rw [lH] at pa
    rw [uH] at pb
    have read {X Z f t l : M.obj}
        (k : NativeOrdinalPowerPack M X Z α (M.ordered f (M.ordered t l))) :
        NativeOrdinalPowerRecord M X Z α f t l := by
      obtain ⟨F,T,L,_,rfl,e,rr⟩ := k
      obtain ⟨rfl,h⟩ := ordered_inj (M := M) e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
      exact rr
    have aa : OrdPowerPresentation M (M.app BX a) (M.app MU a) α F T L :=
      (native_ordinal_power_record_exact (sc _ aS)).mp (read pa)
    have bb : OrdPowerPresentation M (M.app BX b) (M.app MU b) α F' T' L' :=
      (native_ordinal_power_record_exact (sc _ bS)).mp (read pb)
    have pr := proj _ ii
    rw [map_at lo ai,map_at hi bi,pyr] at pr
    refine ⟨M.app BX a,M.app BX b,M.app MU a,M.app MU b,F,F',T,T',L,L',r,
      yr.symm ▸ f,aa,bb,pr.1,pr.2,fil _ aS,fil _ bS,sc _ aS,sc _ bS⟩
  obtain ⟨V',J,jm,jr⟩ := native_ordinal_factor_bank cm available
  exact ⟨Q,C,V',J,cm,jm,fun i ii => ⟨cr i ii,jr i ii⟩⟩

end IU13B1.Large
