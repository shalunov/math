import MidpointFormula1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R f g w P a k' σ d T U p z : M.obj} (G : GroupCode M)

def recordAt (σ d : M.obj) := diagram G (M.ordered σ d)

def Accepted (Q R f g w P a σ d : M.obj) :=
  M.sub G.carrier M.K ∧ NormSpace G Q R f g w σ d ∧ Definite G Q d ∧ MidpointLaw G d f P σ a

def Records (M : ZFCModel.{0}) (Q R f g w P a Z : M.obj) :=
  ∀ z, M.mem z Z ↔ ∃ G : GroupCode M, ∃ σ d, z = recordAt G σ d ∧ Accepted G Q R f g w P a σ d

def RecordFormula (M : ZFCModel.{0}) (k Q R f g w P a z : M.obj) :=
  ∃ A m i v σ d B C D E L, B = M.ordered A i ∧ C = M.ordered B v ∧
    D = M.ordered σ d ∧ E = M.ordered m D ∧ z = M.ordered C E ∧
    M.sub A k ∧ Laws M A m i v ∧ M.Product R A L ∧ M.Map σ L A ∧
    ScalarFormula M Q R f g w A m i σ ∧ NormFormula M Q R f g A m i v σ d ∧
    MidFormula M A m v d σ f P a

theorem dRecordFormula (M : ZFCModel.{0}) (k Q R f g w P a z : Nat) :
    M.D (fun s => RecordFormula M (s k) (s Q) (s R) (s f) (s g) (s w) (s P) (s a) (s z)) := by
  unfold RecordFormula
  repeat first | apply dLaws | apply dScalarFormula | apply dNormFormula | apply dMidFormula |
    apply D.sub | apply D.graph | apply D.product | apply D.both | apply D.some | apply D.orderedEq

theorem record_iff (c : Coefficients M Q R f g w) (e : Exponent M Q R T U p f P)
    (ha : M.mem a R) :
    RecordFormula M M.K Q R f g w P a z ↔
    ∃ J : GroupCode M, ∃ σ d, z = recordAt J σ d ∧ Accepted J Q R f g w P a σ d := by
  constructor
  · rintro ⟨A,m,i,v,s,b,_,_,_,_,L,rfl,rfl,rfl,rfl,rfl,h,j,l,y,r,u,t⟩
    obtain ⟨H,rfl,rfl,rfl,rfl⟩ := group_of_laws j
    have act : Action H R s := ⟨L,l,y⟩
    obtain ⟨n,defi⟩ := (norm_formula H c act ((scalar_iff H c act).mp r)).mp u
    exact ⟨H,s,b,rfl,h,n,defi,(mid_formula H e n.norm act ha).mp t⟩
  · rintro ⟨H,s,b,rfl,sub,n,defi,h⟩
    obtain ⟨L,l,y⟩ := n.action
    exact ⟨H.carrier,H.mul,H.id,H.inv,s,b,_,_,_,_,L,rfl,rfl,rfl,rfl,rfl,sub,laws H,l,y,
      (scalar_iff H c n.action).mpr n.laws,(norm_formula H c n.action n.laws).mpr ⟨n,defi⟩,
      (mid_formula H e n.norm n.action ha).mpr h⟩

theorem Records.read {Z : M.obj} (r : Records M Q R f g w P a Z) :
    M.mem (recordAt G σ d) Z ↔ Accepted G Q R f g w P a σ d := by
  constructor
  · intro h
    obtain ⟨J,ρ,b,k,l⟩ := (r _).mp h
    obtain ⟨rfl,o⟩ := same_diagram G k
    obtain ⟨rfl,rfl⟩ := ordered_inj o
    exact l
  · exact fun h => (r _).mpr ⟨G,σ,d,rfl,h⟩

end IU1796.History
