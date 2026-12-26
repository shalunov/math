import IU844Branch
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D F G r t s p i j n k x d m H code S Z f y z u V T h : M}
set_option maxHeartbeats 32000000
set_option maxRecDepth 8100

def Seen (w c S D code z T n r x : M) : Prop :=
  ∃ i s f F t, Cell w c S D code z T n r i s ∧ Travels w c S D code z T r f F t ∧
    ∃ j, j ∈ᵐ i ∧ Cross F j x

def LimitAt (w c S D code z T n y : M) : Prop :=
  ∀ r x, r ∈ᵐ c → Seen w c S D code z T n r x → x ∈ᵐ y

def Limits (w c S D code z T h : M) : Prop :=
  Maps h w w ∧ ∀ n y, App h n y → LimitAt w c S D code z T n y

def Gap (w c S D code z T n r j : M) : Prop :=
  ∃ m l i s d u, m ∈ᵐ w ∧ Sub n m ∧ Succ m l ∧ Cell w c S D code z T m r i s ∧
    Cell w c S D code z T l r d u ∧ i ∈ᵐ j ∧ j ∈ᵐ d

def Reserved (w c S D code z T n x r : M) : Prop :=
  ∃ f F t j, Travels w c S D code z T r f F t ∧ Interval F j x ∧ Gap w c S D code z T n r j

theorem FO.seen (w c S D code z T : M) : Internal₃ (Seen w c S D code z T) := by
  intro α n r x hn hr hx
  have hx₆ := FO.lift (FO.lift₅ hx)
  unfold Seen
  repeat' first | apply FO.cell | apply FO.travels | apply FO.cross | in_step

theorem FO.limitAt (w c S D code z T : M) : Internal₂ (LimitAt w c S D code z T) := by
  intro α n y hn hy
  unfold LimitAt
  repeat' first | apply FO.seen | in_step

theorem FO.gap (w c S D code z T : M) : Internal₃ (Gap w c S D code z T) := by
  intro α n r j hn hr hj
  have hn₆ := FO.lift (FO.lift₅ hn)
  have hn₇ := FO.lift hn₆
  have hr₆ := FO.lift (FO.lift₅ hr)
  have hj₆ := FO.lift (FO.lift₅ hj)
  unfold Gap Sub
  repeat' first | apply FO.cell | apply FO.succ | in_step

theorem FO.reserved (w c S D code z T : M) : Internal₃ (Reserved w c S D code z T) := by
  intro α n x r hn hx hr
  unfold Reserved
  repeat' first | apply FO.travels | apply FO.interval | apply FO.gap | in_step

theorem Interval.move (p : Interval F j x) (zf : ZF M) (hw : Omega w)
    (dw : d ∈ᵐ w) (jd : j ∈ᵐ d) (pref : PrefixEq F G d) : Interval G j x := by
  obtain ⟨⟨e,fe,xe⟩,first⟩ := p
  refine ⟨⟨e,(pref j jd e).1 fe,xe⟩,?_⟩
  rintro i ij ⟨u,gu,xu⟩
  exact first i ij ⟨u,(pref i (zf.transitiveNat hw dw j jd i ij) u).2 gu,xu⟩

namespace Forest
variable (a : Forest w c b S Z D code H z T)
include a

theorem limitAt (nw : n ∈ᵐ w) : ∃ y, y ∈ᵐ w ∧ LimitAt w c S D code z T n y := by
  let R := Seen w c S D code z T n
  have dr : Internal₂ R := fun hr hx => FO.seen w c S D code z T (FO.const n) hr hx
  have lb : LocallyBounded w c R := by
    intro r rc
    obtain ⟨i,s,cs,_⟩ := a.cells nw rc
    obtain ⟨y,yw,limit⟩ := a.toArena.boundWord cs.1.2.1 cs.1.2.2.1
    refine ⟨n,y,nw,yw,?_⟩
    rintro t x tc rt ⟨d,u,f,F,v,cu,travel,j,jd,e,fe,xe⟩
    obtain ⟨rfl,rfl⟩ := a.unique nw tc (cs.near rt) cu
    have sf := travel.1.2 n i s nw cu
    exact a.zf.transitiveNat a.hw yw e (limit f F v travel.2 sf j e jd fe) x xe
  exact lb.uniform a.zf a.hw ⟨b,a.tb,a.cb⟩ dr

theorem limits : ∃ h, Limits w c S D code z T h := by
  have dr : Internal₃ (fun n _ y => LimitAt w c S D code z T n y) :=
    fun hn _ hy => FO.limitAt w c S D code z T hn hy
  obtain ⟨h,mh,pick⟩ := a.zf.selectRun (R := fun n _ y => LimitAt w c S D code z T n y) a.hw dr
  refine ⟨h,mh,?_⟩
  intro n y ny
  have nw := mh.1.domain ny
  obtain ⟨s,ms,eq⟩ := a.zf.initial mh (a.zf.natSub a.hw nw)
  exact pick n s y nw ms eq ny (a.limitAt nw)

theorem reservedNear (p : Reserved w c S D code z T n x r) :
    ∃ l, l ∈ᵐ w ∧ Stable c (Reserved w c S D code z T) n x r l := by
  obtain ⟨f,F,t,j,tv,it,m,l,i,s,d,u,mw,nm,sl,cs,cu,ij,jd⟩ := p
  have lw := a.zf.smem a.hw mw sl
  refine ⟨l,lw,?_⟩
  intro v vc rv
  obtain ⟨g,G,t',tv'⟩ := a.travels vc
  have eq := (a.sameStop lw cu tv tv' rv).1
  exact ⟨g,G,t',j,tv',it.move a.zf a.hw cu.1.2.1 jd eq,m,l,i,s,d,u,mw,nm,sl,
    cs.near (rv.shorten sl.sub),cu.near rv,ij,jd⟩

end Forest
end IU844
