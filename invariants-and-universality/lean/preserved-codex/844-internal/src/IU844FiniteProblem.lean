import IU844AtomicPrice
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D H code μ r s t u f g n j x y k i d A V E P coin ε o z L' N W Y m Z X : M}
set_option maxHeartbeats 24000000
set_option maxRecDepth 7100

/-- The unresolved alternative involves only finite word counts and a
common schedule of read lengths. The threshold for a dual reserve can
be smaller than the strict threshold for legal offers. -/
def AtomicFailure (w c b : M) : Prop :=
  ∃ n P, n ∈ᵐ w ∧ (∀ U, U ∈ᵐ P → Clopen w c U) ∧
    (¬ ∃ L, OffersOnly w c n P L) ∧
    ∀ μ m j d, Maps μ w w → m ∈ᵐ w → Succ m j → Succ j d →
      ∃ l, l ∈ᵐ w ∧ ¬ FinitePrices w c b P μ d l

theorem FailedDual.atomic (bad : FailedDual w c) (zf : ZF M) (hw : Omega w)
    (fair : Fair w c coin) (tb : Two b) (cb : FuncSpace w b c) : AtomicFailure w c b := by
  obtain ⟨n,P,nw,cl,no,fail⟩ := bad
  obtain ⟨D,hd⟩ := zf.doubleRun hw
  obtain ⟨H,hh⟩ := zf.histories hw
  obtain ⟨code,mc,inj⟩ := zf.historyCode hw hd hh
  obtain ⟨z,ez,zw⟩ := hw.1.1
  obtain ⟨o,so,_⟩ := hw.1.2 z zw
  refine ⟨n,P,nw,cl,no,?_⟩
  intro μ m j d mm mw sj sd
  have a : Reader w c b D H code μ := ⟨zf,hw,tb,cb,hd,hh,mc,inj,mm⟩
  obtain ⟨ε,⟨k,l,sk,sl,dy⟩,pos⟩ := fair.eps zf hw mw
  obtain rfl := zf.succUnique sj sk
  obtain rfl := zf.succUnique sd sl
  by_contra all
  refine fail m ε mw ⟨j,d,sj,sd,dy⟩ pos
    (a.atomicPrice fair ez so cl (zf.smem hw (zf.smem hw mw sj) sd) dy ?_)
  exact fun u uw => Classical.byContradiction (fun h => all ⟨u,uw,h⟩)

end IU844
