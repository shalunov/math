import IU844Dichotomy
/-! The sparse argument needed for the compact separation map. This uses
two applications of the open tail test and one game on the internal naturals.
It does not require enumerating quotient representatives. -/
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D F G r t s p i j n k x d m H code S Z f y z u V T h q Y τ A B g coin : M}
set_option maxHeartbeats 23000000
set_option maxRecDepth 7800

theorem Forest.boundRead (a : Forest w c b S Z D code H z T)
    (pay : SparsePayoff w c q τ A g D code Z)
    (hf : Fair w c coin) (hq : Maps q c Y) (ht : FullLaw w Y τ)
    (zero : RawZero w c coin q τ) (dom : Outside w c B A)
    (read : ReadsAll w B A g) (cont : ContinuousRead w A g) :
    ∃ h E, Maps h w w ∧ Exceptional w A g h E ∧ Small q τ E := by
  obtain ⟨h,lim⟩ := a.limits
  obtain ⟨r,U,rc,small,ok⟩ := (a.rare pay).thin a.zf a.hw ⟨b,a.tb,a.cb⟩ hf zero dom read cont
  obtain ⟨f,F,t,tv⟩ := a.travels rc
  obtain ⟨V,small',ok'⟩ := (a.toArena.valid pay tv.2).1
  obtain ⟨E,hE⟩ := a.zf.sep (fun x => ∃ v, App g x v ∧ ¬ EventualLE w v h) A (by
    unfold EventualLE Sub
    inside)
  refine ⟨h,E,lim.1,hE,Small.union_cover a.zf hq ht small' small ?_⟩
  intro x xe
  obtain ⟨xa,v,xv,bad⟩ := (hE x).1 xe
  have mv := (read.2 x v xa xv).1
  exact (often_or a.zf a.hw mv lim.1 bad
    (P := MatchValue w D code F t) (Q := fun n l => Reserved w c S D code z T n l r)
    (fun _ _ _ nw lw hy yl => a.dichotomy pay lim rc tv nw lw hy yl)).imp
      (ok' x v xa xv) (ok x v xa xv)

theorem AD.boundRead (ad : AD w) (zf : ZF M) (hw : Omega w) (hc : Cantor w c)
    (hf : Fair w c coin) (hq : Maps q c Y) (ht : FullLaw w Y τ)
    (zero : RawZero w c coin q τ) (hd : DoubleRun w D)
    (hh : Histories w H) (mc : Maps code H w) (inj : InjectiveGraph code)
    (dom : Outside w c B A) (read : ReadsAll w B A g) (cont : ContinuousRead w A g) :
    ∃ h E, Maps h w w ∧ Exceptional w A g h E ∧ Small q τ E := by
  obtain ⟨Z,S,pay,win⟩ := ad.sparseSecond zf hw hc hf hd inj zero dom read cont
  obtain ⟨z,ez⟩ := zf.empty
  obtain ⟨b,tb,cb⟩ := hc
  have arena : Arena w c b S Z D code H z :=
    ⟨zf,hw,tb,cb,hd,hh,mc,inj,ez,win,fun _ mf => win.route zf hw hd pay mf⟩
  obtain ⟨T,tree⟩ := arena.forest
  exact tree.boundRead pay hf hq ht zero dom read cont

end IU844
