import IU844Window
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D F G r t s p i j n k x d m H code S Z f y z u V T h q τ A g : M}
set_option maxHeartbeats 30000000
set_option maxRecDepth 7800

/-- A value belongs to the first node (in code order) whose recorded
history has an endpoint beyond it. -/
def Exposed (w c S D code T k x : M) : Prop :=
  ∃ i s f F t, i ∈ᵐ w ∧ Maps s i w ∧ Entry code T k s ∧
    Route w c S D f F t ∧ PrefixEq s f i ∧ ∃ j, j ∈ᵐ i ∧ Cross F j x

def FirstExposure (w c S D code T k x : M) : Prop :=
  Exposed w c S D code T k x ∧ ∀ j, j ∈ᵐ k → ¬ Exposed w c S D code T j x

namespace Forest
variable (a : Forest w c b S Z D code H z T)
include a

theorem exposure (pay : SparsePayoff w c q τ A g D code Z) (nw : n ∈ᵐ w) (rc : r ∈ᵐ c)
    (p : Reserved w c S D code z T n x r) :
    ∃ l k, n ∈ᵐ l ∧ l ∈ᵐ w ∧ Node w D z l r k ∧ FirstExposure w c S D code T k x := by
  obtain ⟨f,F,t,j,tv,it,m,l,i,s,d,u,mw,nm,sl,cs,cu,ij,jd⟩ := p
  have lw := a.zf.smem a.hw mw sl
  obtain ⟨k,nk,eu⟩ := cu.2
  have nl := (sl n).2 ((a.zf.natLE a.hw nw mw).1 nm)
  have uf := tv.1.2 l d u lw cu
  have link := (a.link mw sl rc cs cu).1
  obtain ⟨y,uy,past⟩ := link.2.2
  have fy := (uf i (cu.1.2.2.1.1.domain uy) y).1 uy
  have mf := tv.2.2.1
  obtain ⟨e,fe⟩ := mf.1.total cs.1.2.1
  have ew := mf.2 i e cs.1.2.1 fe
  have ye := (a.toArena.valid pay tv.2).2.2 i y e fy fe
  have yw := a.zf.natSub a.hw ew y ye
  refine ⟨l,k,nl,lw,nk,⟨d,u,f,F,t,cu.1.2.1,cu.1.2.2.1,eu,tv.2,uf,j,jd,it.1⟩,?_⟩
  rintro k' kk ⟨d',u',g',G,v,dw,mu,entry,run,ug,o,od,e',ge,xe⟩
  have ey := past l k k' sl nk kk d' u' dw mu entry g' G v run ug o e' od ge
  have xy := a.zf.transitiveNat a.hw yw e' ey x xe
  exact it.2 i ij ⟨e,fe,a.zf.transitiveNat a.hw ew y ye x xy⟩

theorem rare (pay : SparsePayoff w c q τ A g D code Z) :
    Rare w c (Reserved w c S D code z T) := by
  refine ⟨FO.reserved w c S D code z T,fun _ _ _ _ _ _ p => a.reservedNear p,?_⟩
  intro n d x r s nw sd _ rc sc p q
  obtain ⟨l,k,nl,lw,nk,ek⟩ := a.exposure pay nw rc p
  obtain ⟨m,j,_,mw,nj,ej⟩ := a.exposure pay nw sc q
  have kj : k = j := by
    rcases a.zf.trichotomy a.hw nk.index nj.index with h|h|h
    · exact absurd ek.1 (ej.2 k h)
    · exact h
    · exact absurd ej.1 (ek.2 j h)
  subst j
  exact (nk.ident nj a.zf a.hw a.hd a.zero lw mw).2.shorten (a.zf.succSub a.hw lw sd nl)

end Forest
end IU844
