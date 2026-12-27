import IU4102InternalCutList
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def FirstSplit (X R i x y : V) : Prop :=
  x ∈ X ∧ y ∈ X ∧ meet R i x y ∧ ¬ rel R i x y

def RichPoint (a X R d : V) : Prop :=
  d ∈ X ∧ ∀ i, i ∈ a → ∃ y, FirstSplit X R i d y

theorem firstFailure (H : ZF V) {X R k x y : V} (hk : ord k)
    (hx : x ∈ X) (hy : y ∈ X) (n : ¬ meet R k x y) :
    ∃ i, i ∈ k ∧ FirstSplit X R i x y := by
  obtain ⟨s,e⟩ := sep H k (fun i => ¬ rel R i x y) (.imp (relF 1 0 2 3) .bot)
    (push R (push x fun _ => y)) (by intro; simp only [relS,sat,push,Not])
  obtain ⟨i,is',min'⟩ := H.2.1 s (fun vs => n fun i ik =>
    Classical.byContradiction fun bad => vs i ((e i).mpr ⟨ik,bad⟩))
  obtain ⟨ik,bad⟩ := (e i).mp is'
  exact ⟨i,ik,hx,hy,fun j ji => Classical.byContradiction fun err =>
    min' j ji ((e j).mpr ⟨hk.1 i ik j ji,err⟩),bad⟩

theorem Observed.reverse {t f x y : V} (p : Observed t f x y) : Observed t f y x := by
  obtain ⟨A,D,z,xA,yD,u,v⟩ := p
  exact ⟨D,A,z,yD,xA,v,u⟩

theorem Observed.join {t f x y z : V} {T U : V → Prop} (gt : graph t T U)
    (gf : fam f U) (p : Observed t f x y) (q : Observed t f y z) : Observed t f x z := by
  obtain ⟨A,D,m,xA,yD,Am,Dm⟩ := p
  obtain ⟨D',B,n,yD',zB,Dn,Bn⟩ := q
  have e := unique gt yD' yD
  subst D'
  exact ⟨A,B,n,xA,zB,(unique gf Dm Dn) ▸ Am,Bn⟩

theorem FixedDiagram.evaluateRank {w a L C E Q W P A G K M X B F' R Y q O i x y : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ia : i ∈ a) (hx : x ∈ X) (hy : y ∈ X) :
    rel R i x y ↔ LabelAgree F' i x y :=
  (h.atRank i x y ia).trans ⟨fun p => (h.comparison i x y ia).mpr p.2.2,
    fun l => ⟨hx,hy,(h.comparison i x y ia).mp l⟩⟩

theorem FixedDiagram.splitSymm {w a L C E Q W P A G K M X B F' R Y q O i x y : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (ia : i ∈ a) (s : FirstSplit X R i x y) : FirstSplit X R i y x := by
  have eq := h.equivalence (ha.1 i ia) (show sub X X from fun _ h => h)
  exact ⟨s.2.1,s.1,eq.2.1 x y s.1 s.2.1 s.2.2.1,fun r =>
    s.2.2.2 ((h.evaluateRank ia s.1 s.2.1).mpr
      (labelSymm ((h.evaluateRank ia s.2.1 s.1).mp r)))⟩

theorem FixedDiagram.splitExtension {w a L C E Q W P A G K M X B F' R Y q O i j x y z : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (ha : ord a) (ia : i ∈ a) (oj : ord j) (ij : i ∈ j) (s : FirstSplit X R i x y)
    (hz : z ∈ X) (m : meet R j x z) : FirstSplit X R i z y := by
  have eq := h.equivalence (ha.1 i ia) (show sub X X from fun _ h => h)
  have mi : meet R i x z := fun k ki => m k (oj.1 i ij k ki)
  refine ⟨hz,s.2.1,eq.2.2 z x y hz s.1 s.2.1 (eq.2.1 x z s.1 hz mi) s.2.2.1,?_⟩
  intro r
  exact s.2.2.2 ((h.evaluateRank ia s.1 s.2.1).mpr (labelTrans h.labels
    ((h.evaluateRank ia s.1 hz).mp (m i ij)) ((h.evaluateRank ia hz s.2.1).mp r)))

end IU4102.Native
