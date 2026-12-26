import IU841Match

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y v : M}

def band (h : d.Inputs K) (i k : NatI h.zf) (a : Money h.zf) :=
  grid h i k ≤ a ∧ a < grid h i k.next.next

theorem bandLe (h : d.Inputs K) {a b : Money h.zf}
    (u : ∀ i, ∃ k, band h i k a ∧ band h i k b) : a ≤ b := by
  apply NN.squeeze
  intro i
  obtain ⟨k,ha,hb⟩ := u i.next
  have e : grid h i.next k.next.next = grid h i.next k + grid h i 1 := by
    rw [← gridStep h i 1, ← gridAdd, ← add_assoc,NN.addOne,NN.addOne]
  exact ha.2.le.trans (e.le.trans (add_le_add hb.1 (gridSmall _ _)))

theorem bandSum (h : d.Inputs K) {hx : fn d.N d.N x} {hy : fn d.N d.N y}
    {a b : Money h.zf} (fx : fits h hx a) (fy : fits h hy b) (i : NatI h.zf) :
    band h i (dig h.zf hx i + dig h.zf hy i) (a+b) := by
  constructor
  · rw [gridAdd]
    exact add_le_add (fx i).1 (fy i).1
  · have u := add_lt_add (fx i).2 (fy i).2
    unfold high at u
    rw [← gridAdd,NN.addNext,NN.nextAdd] at u
    exact u

theorem fitsSum (h : d.Inputs K) {hx : d.num x} {hy : d.num y} {hv : d.num v}
    {a b c : Money h.zf} (fx : fits h hx.1 a) (fy : fits h hy.1 b) (fv : fits h hv.1 c) :
    d.plus x y v ↔ a + b = c := by
  constructor
  · intro p
    have t (i : NatI h.zf) : ∃ k, band h i k (a+b) ∧ band h i k c := by
      let l := dig h.zf hx.1 i
      let m := dig h.zf hy.1 i
      let n := dig h.zf hv.1 i
      obtain ⟨r,ar,er⟩ := p.2.2.2 _ _ _ _ (digitAt h.zf hx.1 i) (digitAt h.zf hy.1 i)
        (digitAt h.zf hv.1 i)
      have eq := addUnique h.zf ar (addVal h.zf l m)
      subst r
      have e : l+m = n ∨ (l+m).next = n :=
        er.imp (fun t => NN.ext t) (fun t => nextEq h.zf t)
      refine ⟨l+m,bandSum h fx fy i,?_,?_⟩
      · apply LE.le.trans _ (fv i).1
        apply (gridLe h i (l+m) n).mpr
        exact e.elim (fun e => e.le) (fun e => (NN.nextGt _).le.trans e.le)
      · refine lt_of_lt_of_le (fv i).2 ((gridLe h i n.next _).mpr ?_)
        rcases e with e|e
        · rw [e]
          exact (NN.nextGt _).le
        · rw [e]
    exact le_antisymm (bandLe h t) (bandLe h fun i =>
      let ⟨k,u,v⟩ := t i
      ⟨k,v,u⟩)
  · intro e
    subst c
    refine ⟨hx,hy,hv,?_⟩
    intro j r s t jr js jt
    let i : NatI h.zf := ⟨j,(apTyped hx.1.1 jr).1⟩
    rw [apUnique hx.1 jr (digitAt h.zf hx.1 i),apUnique hy.1 js (digitAt h.zf hy.1 i),
      apUnique hv.1 jt (digitAt h.zf hv.1 i)]
    let k := dig h.zf hx.1 i + dig h.zf hy.1 i
    have u := bandSum h fx fy i
    have eq := discrete h.zf (k := k) (v := dig h.zf hv.1 i)
      ((gridLt h i _ _).mp (lt_of_le_of_lt u.1 (fv i).2))
      ((gridLt h i _ _).mp (lt_of_le_of_lt (fv i).1 u.2))
    refine ⟨_,addVal h.zf _ _,?_⟩
    rcases eq with e|e
    · exact .inl (congrArg NN.val e.symm)
    · right
      rw [e]
      exact k.step

theorem matchPlus (h : d.Inputs K) {a b c : M}
    (mx : matchCut d x a) (my : matchCut d y b) (mv : matchCut d v c) :
    d.plus x y v ↔ IU842.plus d.z d.w a b c := by
  obtain ⟨hx,ha,fx⟩ := (matchIff h).mp mx
  obtain ⟨hy,hb,fy⟩ := (matchIff h).mp my
  obtain ⟨hv,hc,fv⟩ := (matchIff h).mp mv
  rw [fitsSum h (hx := hx) (hy := hy) (hv := hv) fx fy fv]
  have s := Mass.sum (h := zf842 h.zf) ⟨a,ha⟩ ⟨b,hb⟩
  exact ⟨fun e => by rw [e] at s; exact s,fun p => Mass.ext ((zf842 h.zf).plusUnique s p)⟩
end
end IU841.Link
