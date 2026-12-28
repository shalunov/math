import SharpCodeUniverse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Read a tag-selected table on two actual internal indices. -/
def sharpTagAt (V : ZFCModel.{0}) (e tag i j : V.obj) : Prop :=
  ∃ a, V.atPair e tag a ∧ V.atPair a i j

/-- Parser record rank test. Only connective tags are required to
decrease; an atomic operand such as a variable index need not. -/
def sharpParserRanks (V : ZFCModel.{0}) (Child e k : V.obj) : Prop :=
  ∀ tag i j n m, V.mem tag Child → sharpTagAt V e tag i j →
    V.atPair k i n → V.atPair k j m → V.mem m n

/-- Real Separation obtains the set of ranked code roots and the exact
internal function assigning them their checked prior rank. The same
parser record is retained when reading a different root. -/
theorem sharp_ranked_code_universe (V : ZFCModel.{0}) (Tags Child : V.obj) :
    ∃ P Codes Rank,
      V.Product V.omega V.omega P ∧ V.Map Rank Codes V.omega ∧
      (∀ c, V.mem c Codes ↔ ∃ e k i, V.Map e Tags (V.power P) ∧
        V.Map k V.omega V.omega ∧ V.mem i V.omega ∧
        c = V.ordered (V.ordered e k) i ∧ sharpParserRanks V Child e k) ∧
      (∀ e k i, V.Map e Tags (V.power P) → V.Map k V.omega V.omega →
        V.mem i V.omega → sharpParserRanks V Child e k →
        V.app Rank (V.ordered (V.ordered e k) i) = V.app k i) := by
  obtain ⟨P,_,_,C,hP,_,_,raw⟩ := sharp_code_universe V Tags
  obtain ⟨Codes,hC⟩ := V.cut C (V.env Child)
    (fun s => ∃ e k i g, g = V.ordered e k ∧ s 0 = V.ordered g i ∧
      sharpParserRanks V (s 1) e k)
    (by unfold sharpParserRanks sharpTagAt; int16410)
  change ∀ c, V.mem c Codes ↔ V.mem c C ∧
    (∃ e k i g, g = V.ordered e k ∧ c = V.ordered g i ∧ sharpParserRanks V Child e k) at hC
  have code (c : V.obj) : V.mem c Codes ↔ ∃ e k i, V.Map e Tags (V.power P) ∧
      V.Map k V.omega V.omega ∧ V.mem i V.omega ∧
      c = V.ordered (V.ordered e k) i ∧ sharpParserRanks V Child e k := by
    constructor
    · intro h
      obtain ⟨inC,e,k,i,_,rfl,q,d⟩ := (hC _).mp h
      obtain ⟨a,b,j,ha,hb,hj,r⟩ := (raw _).mp inC
      obtain ⟨s,rfl⟩ := ordered_inj (M := V) (q.symm.trans r)
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) s
      exact ⟨e,k,i,ha,hb,hj,q,d⟩
    · rintro ⟨e,k,i,he,hk,hi,rfl,h⟩
      exact (hC _).mpr ⟨(raw _).mpr ⟨e,k,i,he,hk,hi,rfl⟩,e,k,i,_,rfl,rfl,h⟩
  let value (c n : V.obj) := ∃ e k i, c = V.ordered (V.ordered e k) i ∧ V.atPair k i n
  obtain ⟨Rank,hRank⟩ := V.relate Codes V.omega (V.env Codes)
    (fun s => ∃ e k i g, g = V.ordered e k ∧ s 0 = V.ordered g i ∧ V.atPair k i (s 1))
    (by int16410)
  have hr : V.Rel Codes V.omega Rank value := by
    refine ⟨hRank.1,?_⟩
    intro c n hc hn
    exact (hRank.2 c n hc hn).trans ⟨fun ⟨e,k,i,_,rfl,q,p⟩ => ⟨e,k,i,q,p⟩,
      fun ⟨e,k,i,q,p⟩ => ⟨e,k,i,_,rfl,q,p⟩⟩
  have uniq (e k i n : V.obj) (mk : V.Map k V.omega V.omega)
      (q : value (V.ordered (V.ordered e k) i) n) : n = V.app k i := by
    obtain ⟨a,b,j,t,r⟩ := q
    obtain ⟨s,rfl⟩ := ordered_inj (M := V) t
    obtain ⟨_,rfl⟩ := ordered_inj (M := V) s
    exact (map_at mk r).symm
  have total (c : V.obj) (hc : V.mem c Codes) :
      ∃ n, V.mem n V.omega ∧ value c n ∧ ∀ m, V.mem m V.omega →
        value c m → m = n := by
    obtain ⟨e,k,i,_,hk,hi,rfl,_⟩ := (code _).mp hc
    exact ⟨V.app k i,(hk.2 i hi).1,⟨e,k,i,rfl,(hk.2 i hi).2⟩,
      fun m _ z => uniq e k i m hk z⟩
  obtain ⟨mr,rv⟩ := hr.map total
  refine ⟨P,Codes,Rank,hP,mr,code,?_⟩
  intro e k i he hk hi d
  exact uniq e k i _ hk (rv _ ((code _).mpr ⟨e,k,i,he,hk,hi,rfl,d⟩))

end IU13B2.Dyadic.InternalTree.Loom
