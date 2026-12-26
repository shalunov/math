import IU844Charge
/-! Each decision on an output bit reads one entry of an internal binary
table, indexed by the bit position and the appropriate input prefix. -/
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b D H code μ M' r t s f g n j x y k i d A V : M}
set_option maxHeartbeats 29000000
set_option maxRecDepth 7600

def Address (w D code μ t n k : M) : Prop :=
  ∃ i s j, App μ n i ∧ Maps s i w ∧ PrefixEq s t i ∧ App code s j ∧ PairCode w D n j k

def BitTable (w D code μ r t y : M) : Prop :=
  ∀ n k a, n ∈ᵐ w → Address w D code μ t n k → App r k a → App y n a

def Decoder (w c D code μ r f : M) : Prop :=
  Maps f c c ∧ ∀ t y, App f t y → BitTable w D code μ r t y

theorem FO.address (w D code μ : M) : Internal₃ (Address w D code μ) := by
  intro α t n k ht hn hk
  unfold Address
  repeat' first | apply FO.maps | apply FO.pref | apply FO.pairCode | in_step

theorem FO.bitTable (w D code μ : M) : Internal₃ (BitTable w D code μ) := by
  intro α r t y hr ht hy
  unfold BitTable
  repeat' first | apply FO.address | in_step

theorem FO.decoder (w c D code μ : M) : Internal₂ (Decoder w c D code μ) := by
  intro α r f hr hf
  unfold Decoder
  repeat' first | apply FO.maps | apply FO.bitTable | in_step

structure Reader (w c b D H code μ : M) : Prop where
  zf : ZF M
  hw : Omega w
  tb : Two b
  cb : FuncSpace w b c
  hd : DoubleRun w D
  hh : Histories w H
  mc : Maps code H w
  inj : InjectiveGraph code
  mm : Maps μ w w

theorem Address.value (a : Address w D code μ t n k) : k ∈ᵐ w := by
  obtain ⟨_,_,_,_,_,_,_,p⟩ := a
  exact p.value

namespace Reader
variable (a : Reader w c b D H code μ)
include a

theorem addr (tc : t ∈ᵐ c) (nw : n ∈ᵐ w) : ∃! k, Address w D code μ t n k := by
  obtain ⟨i,mi⟩ := a.mm.1.total nw
  have iw := a.mm.2 n i nw mi
  obtain ⟨s,ms,st⟩ := a.zf.initial (((a.cb t).1 tc).widen (a.tb.sub a.zf a.hw))
    (a.zf.natSub a.hw iw)
  have sh := (a.hh s).2 ⟨i,iw,ms⟩
  obtain ⟨j,sj⟩ := a.mc.1.total sh
  obtain ⟨k,pk,un⟩ := a.hd.pairTotal a.zf a.hw nw (a.mc.2 s j sh sj)
  refine ⟨k,⟨i,s,j,mi,ms,st,sj,pk⟩,?_⟩
  rintro l ⟨d,u,v,md,mu,ut,uv,pl⟩
  obtain rfl := a.mm.1.unique mi md
  obtain rfl := a.zf.graph_ext ms.1 mu.1 (st.trans ut.symm)
  obtain rfl := a.mc.1.unique sj uv
  exact un l pl

theorem move (p : Address w D code μ t n k) (mi : App μ n i) (eq : PrefixEq t s i) :
    Address w D code μ s n k := by
  obtain ⟨d,u,v,md,mu,ut,uv,pk⟩ := p
  obtain rfl := a.mm.1.unique mi md
  exact ⟨i,u,v,mi,mu,ut.trans eq,uv,pk⟩

theorem table (rc : r ∈ᵐ c) (tc : t ∈ᵐ c) :
    ∃! y, y ∈ᵐ c ∧ BitTable w D code μ r t y := by
  let R := fun n v => ∃ k, Address w D code μ t n k ∧ App r k v
  have dr : Internal₂ R := by
    intro α n v hn hv
    unfold R
    repeat' first | apply FO.address | in_step
  have mr := (a.cb r).1 rc
  have tt : ∀ n, n ∈ᵐ w → ∃! v, R n v := by
    intro n nw
    obtain ⟨k,pk,un⟩ := a.addr tc nw
    obtain ⟨v,rv⟩ := mr.1.total pk.value
    refine ⟨v,⟨k,pk,rv⟩,?_⟩
    rintro u ⟨l,pl,ru⟩
    obtain rfl := un l pl
    exact mr.1.unique ru rv
  obtain ⟨y,gy,rep⟩ := a.zf.graphOf _ w dr tt
  refine ⟨y,⟨(a.cb y).2 ⟨gy,?_⟩,fun n k v nw pk rv => (rep n v).2 ⟨nw,k,pk,rv⟩⟩,?_⟩
  · intro n v _ nv
    obtain ⟨_,k,pk,rv⟩ := (rep n v).1 nv
    exact mr.2 k v pk.value rv
  · rintro z ⟨zc,tab⟩
    have gz := ((a.cb z).1 zc).1
    refine a.zf.graph_ext gz gy ?_
    intro n nw v
    obtain ⟨k,pk,_⟩ := a.addr tc nw
    obtain ⟨u,ru⟩ := mr.1.total pk.value
    have zu := tab n k u nw pk ru
    have yu := (rep n u).2 ⟨nw,k,pk,ru⟩
    exact ⟨fun h => gz.unique zu h ▸ yu,fun h => gy.unique yu h ▸ zu⟩

theorem decoder (rc : r ∈ᵐ c) : ∃ f, Decoder w c D code μ r f := by
  have dr : Internal₂ (fun t y => y ∈ᵐ c ∧ BitTable w D code μ r t y) :=
    fun ht hy => FO.conj (FO.mem hy (FO.const c)) (FO.bitTable w D code μ (FO.const r) ht hy)
  obtain ⟨f,gf,rep⟩ := a.zf.graphOf (fun t y => y ∈ᵐ c ∧ BitTable w D code μ r t y) c
    dr (fun _ h => a.table rc h)
  exact ⟨f,⟨gf,fun _ _ _ h => ((rep _ _).1 h).2.1⟩,fun _ _ h => ((rep _ _).1 h).2.2⟩

end Reader
end IU844
