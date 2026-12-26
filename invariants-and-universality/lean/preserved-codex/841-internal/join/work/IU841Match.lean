import IU841Floor
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}


def matchCut (d : Data M) (x a : M) :=
  IU842.play d.w x ∧ IU842.cut d.z d.w a ∧
    ∀ i k, IU842.G x i k → floorCode d a i k

theorem defMatch (d : Data M) : IU842.D₂ (matchCut d) := by
  have : Nonempty M := ⟨d.z⟩
  fm

theorem matchIff (h : d.Inputs K) {a : M} :
    matchCut d x a ↔ ∃ (hx : d.num x) (ha : IU842.cut d.z d.w a),
      fits h hx.1 ⟨a,ha⟩ := by
  constructor
  · rintro ⟨px,ha,c⟩
    have hx : fn d.N d.N x := fn842.mp px
    have f : fits h hx ⟨a,ha⟩ := fun i => (floorIff h ⟨a,ha⟩ i (dig h.zf hx i)).mp
      (c _ _ (digitAt h.zf hx i))
    exact ⟨fitNum h f,ha,f⟩
  · rintro ⟨hx,ha,f⟩
    refine ⟨fn842.mpr hx.1,ha,?_⟩
    intro i k ik
    let j : NatI h.zf := ⟨i,(apTyped hx.1.1 ik).1⟩
    rw [apUnique hx.1 ik (digitAt h.zf hx.1 j)]
    exact (floorIff h ⟨a,ha⟩ j (dig h.zf hx.1 j)).mpr (f j)

theorem matchExists (h : d.Inputs K) (hx : d.num x) : ∃! a, matchCut d x a := by
  obtain ⟨a,fa⟩ := realize h hx
  refine ⟨a.val,(matchIff h).mpr ⟨hx,a.ok,fa⟩,?_⟩
  intro b mb
  obtain ⟨_,_,fb⟩ := (matchIff h).mp mb
  exact congrArg Mass.val (fitUnique h fb fa)

theorem matchBack (h : d.Inputs K) {a : M} (ha : IU842.cut d.z d.w a) :
    ∃! x, matchCut d x a := by
  obtain ⟨x,hx,fx⟩ := massToNum h ⟨a,ha⟩
  refine ⟨x,(matchIff h).mpr ⟨hx,ha,fx⟩,?_⟩
  intro y my
  obtain ⟨_,_,fy⟩ := (matchIff h).mp my
  exact graphUnique h fy fx

theorem matchOrder (h : d.Inputs K) {a b : M}
    (mx : matchCut d x a) (my : matchCut d y b) : le x y ↔ sub a b := by
  obtain ⟨_,_,fx⟩ := (matchIff h).mp mx
  obtain ⟨_,_,fy⟩ := (matchIff h).mp my
  exact valLe h fx fy

theorem matchZero (h : d.Inputs K) : matchCut d d.O d.z := by
  refine (matchIff h).mpr ⟨h.zero,(0 : Money h.zf).ok,?_⟩
  intro i
  have eq : dig h.zf h.zero.1 i = 0 := NN.ext
    (apUnique h.zero.1 (digitAt h.zf h.zero.1 i) (h.zeroDigits _ i.nat))
  change grid h i _ ≤ (0 : Money h.zf) ∧ 0 < grid h i _
  rw [eq,gridZero]
  exact ⟨le_rfl,by
    simpa only [gridZero] using (gridLt h i _ _).mpr (NN.nextGt 0)⟩

theorem gridUnit (h : d.Inputs K) (i : NatI h.zf) : grid h i (Dn h i) = 1 := by
  have e : Mass.real (1 : Frac h.zf) = 1 := by
    apply Mass.ext
    refine (zf842 h.zf).cutExt (Mass.real 1).ok (1 : Money h.zf).ok ?_
    intro a b ab
    exact (Mass.rational (Q.ofRat (zf842 h.zf) ab) 1).trans
      ((Q.ltOne _).trans (Mass.isOne.2 a b ab).symm)
  rw [← e]
  have eq : Dn h i * 1 = 1 * Dn h i := by rw [mul_one,one_mul]
  exact le_antisymm (Mass.realLe eq.le) (Mass.realLe eq.ge)

theorem matchOne (h : d.Inputs K) {a : M} (ha : IU842.one d.z d.w a) :
    matchCut d d.I a := by
  have e := (zf842 h.zf).cutExt ha.1 (1 : Money h.zf).ok fun i j ij =>
    (ha.2 i j ij).trans (Mass.isOne.2 _ _ ij).symm
  subst a
  refine (matchIff h).mpr ⟨h.unitCode.1,(1 : Money h.zf).ok,?_⟩
  intro i
  change grid h i (Dn h i) ≤ 1 ∧ (1 : Money h.zf) < grid h i (Dn h i).next
  exact ⟨(gridUnit h i).le,(gridUnit h i) ▸ (gridLt h i _ _).mpr (NN.nextGt (Dn h i))⟩

end
end IU841.Link
