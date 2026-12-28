import IU13BNativeMSFactorCompare

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

structure OrdPowerPresentation (M : ZFCModel.{0}) (B U α F T L : M.obj) : Prop where
  maps : ∀ f, M.mem f F ↔ M.Map f B α
  ordinal : M.Ordinal T
  rank : M.Map L F T
  onto : M.Onto L F T
  less : ∀ f g, M.mem f F → M.mem g F →
    (M.mem (M.app L f) (M.app L g) ↔ MeasureLess M U f g)
  equal : ∀ f g, M.mem f F → M.mem g F →
    (M.app L f = M.app L g ↔ MeasureEq M U f g)

def PullFunction (M : ZFCModel.{0}) (B' p f f' : M.obj) :=
  ∀ a b x y, M.mem a B' → M.atPair p a b → M.atPair f b x → M.atPair f' a y → x = y

theorem def_pull_function_iff {B B' α p f f' : M.obj}
    (pm : M.Map p B' B) (fm : M.Map f B α) (fm' : M.Map f' B' α) :
    PullFunction M B' p f f' ↔ ∀ a, M.mem a B' → M.app f' a = M.app f (M.app p a) := by
  constructor
  · intro h a ha
    have pa := pm.2 _ ha
    exact (h _ _ _ _ ha pa.2 (fm.2 _ pa.1).2 (fm'.2 _ ha).2).symm
  · intro h a b x y ha pb fx fy
    rw [←map_at pm pb] at fx
    exact (map_at fm fx).symm.trans ((h _ ha).symm.trans (map_at fm' fy))

theorem ordinal_power_factor {B B' U U' α F F' T T' L L' p : M.obj}
    (lower : OrdPowerPresentation M B U α F T L)
    (upper : OrdPowerPresentation M B' U' α F' T' L')
    (pm : M.Map p B' B) (pU : MeasuresBy M B' B U' U p)
    (fil : PowerFilter M B U) (fil' : PowerFilter M B' U')
    (sc : ∀ X, M.mem X U → M.sub X B) (sc' : ∀ X, M.mem X U' → M.sub X B') :
    ∃ j, M.Map j T T' ∧
      (∀ f f', M.mem f F → M.mem f' F' → PullFunction M B' p f f' →
        M.app j (M.app L f) = M.app L' f') ∧
      (∀ a b, M.mem a T → M.mem b T →
        (M.mem (M.app j a) (M.app j b) ↔ M.mem a b)) := by
  have compare f h f' h' (fF : M.mem f F) (hF : M.mem h F)
      (f'F : M.mem f' F') (h'F : M.mem h' F')
      (fr : PullFunction M B' p f f') (hr : PullFunction M B' p h h') (b : Bool) :
      LargePred M U' (fun a => OrdCompare M b (M.app f' a) (M.app h' a)) ↔
      LargePred M U (fun a => OrdCompare M b (M.app f a) (M.app h a)) := by
    have fM := (lower.maps _).mp fF
    have hM := (lower.maps _).mp hF
    have f'M := (upper.maps _).mp f'F
    have h'M := (upper.maps _).mp h'F
    exact measuresBy_ordinal_compare pm pU fil fil' sc sc' fM hM f'M h'M
      ((def_pull_function_iff pm fM f'M).mp fr) ((def_pull_function_iff pm hM h'M).mp hr) b
  have eq f h f' h' (fF : M.mem f F) (hF : M.mem h F)
      (f'F : M.mem f' F') (h'F : M.mem h' F')
      (fr : PullFunction M B' p f f') (hr : PullFunction M B' p h h') :
      M.app L' f' = M.app L' h' ↔ M.app L f = M.app L h :=
    (upper.equal _ _ f'F h'F).trans ((compare _ _ _ _ fF hF f'F h'F fr hr false).trans
      (lower.equal _ _ fF hF).symm)
  have lt f h f' h' (fF : M.mem f F) (hF : M.mem h F)
      (f'F : M.mem f' F') (h'F : M.mem h' F')
      (fr : PullFunction M B' p f f') (hr : PullFunction M B' p h h') :
      M.mem (M.app L' f') (M.app L' h') ↔ M.mem (M.app L f) (M.app L h) :=
    (upper.less _ _ f'F h'F).trans ((compare _ _ _ _ fF hF f'F h'F fr hr true).trans
      (lower.less _ _ fF hF).symm)
  have pull f (fF : M.mem f F) : ∃ f', M.mem f' F' ∧ PullFunction M B' p f f' := by
    obtain ⟨f',fm',read⟩ := internal_map_compose pm ((lower.maps _).mp fF)
    exact ⟨f',(upper.maps _).mpr fm',
      (def_pull_function_iff pm ((lower.maps _).mp fF) fm').mpr read⟩
  obtain ⟨J,r⟩ := M.relate T T' (push L (push L' (push B' (M.env p))))
    (fun s => ∃ f f', M.atPair (s 2) f (s 0) ∧ M.atPair (s 3) f' (s 1) ∧
      PullFunction M (s 4) (s 5) f f') (by unfold PullFunction; sets16410)
  change M.Rel T T' J (fun a b => ∃ f f', M.atPair L f a ∧ M.atPair L' f' b ∧
    PullFunction M B' p f f') at r
  obtain ⟨jm,read⟩ := r.map (by
    intro a aT
    obtain ⟨f,fF,rfl⟩ := lower.onto _ aT
    obtain ⟨f',ff',fr⟩ := pull _ fF
    refine ⟨_,(upper.rank.2 _ ff').1,
      ⟨f,f',(lower.rank.2 _ fF).2,(upper.rank.2 _ ff').2,fr⟩,?_⟩
    rintro y _ ⟨g,g',lg,lg',gp⟩
    exact (map_at upper.rank lg').symm.trans ((eq _ _ _ _ (pair_domain lower.rank lg).1 fF
      (pair_domain upper.rank lg').1 ff' gp fr).mpr (map_at lower.rank lg)))
  have fac f f' (fF : M.mem f F) (f'F : M.mem f' F') (p : PullFunction M B' p f f') :
      M.app J (M.app L f) = M.app L' f' :=
    map_at jm ((r.2 _ _ (lower.rank.2 _ fF).1 (upper.rank.2 _ f'F).1).mpr
      ⟨f,f',(lower.rank.2 _ fF).2,(upper.rank.2 _ f'F).2,p⟩)
  refine ⟨J,jm,fac,fun a b aT bT => ?_⟩
  obtain ⟨f,fF,rfl⟩ := lower.onto _ aT
  obtain ⟨h,hF,rfl⟩ := lower.onto _ bT
  obtain ⟨f',f'F,p'⟩ := pull _ fF
  obtain ⟨h',h'F,q'⟩ := pull _ hF
  rw [fac _ _ fF f'F p',fac _ _ hF h'F q']
  exact lt _ _ _ _ fF hF f'F h'F p' q'

end IU13B1.Large
