import IU844Iteration

namespace IU844
universe u
variable {M : Type u} [L.Structure M] {w n m z a b v D s : M}
set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

theorem PairCode.zero (p : PairCode w D a z v) (hz : EmptySet z) :
    ∃ d, App D a d ∧ Succ d v := by
  obtain ⟨d,o,ad,so,h⟩ := p
  obtain rfl := Iter.zero hz h
  exact ⟨d,ad,so⟩

theorem PairCode.prev (p : PairCode w D a m v) (zf : ZF M) (hw : Omega w)
    (hn : n ∈ᵐ w) (s : Succ n m) : ∃ u, PairCode w D a n u ∧ App D u v := by
  obtain ⟨d,o,ad,so,h⟩ := p
  obtain ⟨u,hu,happ⟩ := Iter.prev zf hw hn s h
  exact ⟨u,⟨d,o,ad,so,hu⟩,happ⟩

theorem PairCode.value (p : PairCode w D a b v) : v ∈ᵐ w := by
  obtain ⟨_,_,_,_,h⟩ := p
  exact h.value

theorem PairCode.notZero (p : PairCode w D a b v)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (hb : b ∈ᵐ w) :
    ¬ EmptySet v := by
  let P := fun i => ∀ k, PairCode w D a i k → ¬ EmptySet k
  have dP : PredD (fun x : Fin 1 → M => P (x 0)) := by
    unfold P EmptySet
    repeat' first | apply FO.pairCode | in_step
  refine zf.inductionOn hw P dP ?_ ?_ b hb v p
  · intro i e k h ek
    obtain ⟨d,_,sd⟩ := h.zero e
    exact ek d sd.mem
  · intro i j hi t ih k h ek
    obtain ⟨u,hu,du⟩ := h.prev zf hw hi t
    have eq := hd.injective zf hw u k k du (hd.2.1 k ek)
    exact ih u hu (eq.symm ▸ ek)

theorem PairCode.injective {x y : M}
    (p : PairCode w D a b v) (q : PairCode w D x y v)
    (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D) (hb : b ∈ᵐ w) (hy : y ∈ᵐ w) :
    a = x ∧ b = y := by
  let P := fun i => ∀ j k, j ∈ᵐ w → PairCode w D a i k → PairCode w D x j k → a = x ∧ i = j
  have dP : PredD (fun u : Fin 1 → M => P (u 0)) := by
    unfold P
    repeat' first | apply FO.pairCode | in_step
  refine zf.inductionOn hw P dP ?_ ?_ b hb y v hy p q
  · intro i e j k hj pi pj
    obtain ⟨d,app,s⟩ := pi.zero e
    rcases zf.naturalCases hw hj with e'|⟨l,hl,sl⟩
    · obtain ⟨d',app',s'⟩ := pj.zero e'
      obtain rfl := zf.succInject s s'
      exact ⟨hd.injective zf hw a x d app app',zf.emptyUnique e e'⟩
    · obtain ⟨u,_,du⟩ := pj.prev zf hw hl sl
      exact absurd (hd.even zf hw du) (hd.odd zf hw app s)
  · intro i j hi t ih l k hl pj pl
    obtain ⟨u,pu,du⟩ := pj.prev zf hw hi t
    rcases zf.naturalCases hw hl with e|⟨m,hm,sm⟩
    · obtain ⟨d,app,sd⟩ := pl.zero e
      exact absurd (hd.even zf hw du) (hd.odd zf hw app sd)
    · obtain ⟨u',pu',du'⟩ := pl.prev zf hw hm sm
      obtain rfl := hd.injective zf hw u u' k du du'
      obtain ⟨ax,rfl⟩ := ih m u hm pu pu'
      exact ⟨ax,zf.succUnique t sm⟩

/-- Push a digit to the front of the code. Use the zero digit after the
specified domain so that the step relation is total at every natural. -/
def Push (w D s z i x y : M) : Prop :=
  ∃ j, (App s i j ∨ (j = z ∧ ¬ ∃ k, App s i k)) ∧ PairCode w D j x y

def Numbered (w D z n s k : M) : Prop :=
  Maps s n w ∧ Iter w z (Push w D s z) n k

theorem FO.push (w D z : M) {α : Type} {s i x y : (α → M) → M}
    (hs : TermD s) (hi : TermD i) (hx : TermD x) (hy : TermD y) :
    PredD (fun v => Push w D (s v) z (i v) (x v) (y v)) := by
  unfold Push
  repeat' first | apply FO.pairCode | in_step

theorem FO.numbered (w D z : M) : Internal₃ (Numbered w D z) := by
  intro α n s k hn hs hk
  unfold Numbered Iter EmptySet
  have hs₆ := FO.lift (FO.lift₅ hs)
  repeat' first | apply FO.maps | apply FO.succ | apply FO.push | in_step

theorem Maps.numbered (ms : Maps s n w) (zf : ZF M) (hw : Omega w) (hd : DoubleRun w D)
    (hz : EmptySet z) (hn : n ∈ᵐ w) : ∃! k, Numbered w D z n s k := by
  have d : Internal₃ (Push w D s z) := fun hi hx hy => FO.push w D z (FO.const s) hi hx hy
  have tot : ∀ i x, i ∈ᵐ w → x ∈ᵐ w → ∃! y, y ∈ᵐ w ∧ Push w D s z i x y := by
    intro i x _ hx
    let R := fun j => App s i j ∨ (j = z ∧ ¬ ∃ k, App s i k)
    have read : ∃! j, R j := by
      by_cases h : ∃ j, App s i j
      · obtain ⟨j,hj⟩ := h
        exact ⟨j,.inl hj,fun _ r => r.elim (fun a => ms.1.unique a hj)
          (fun a => absurd ⟨j,hj⟩ a.2)⟩
      · exact ⟨z,.inr ⟨rfl,h⟩,fun a r => r.elim (fun g => absurd ⟨a,g⟩ h) And.left⟩
    obtain ⟨j,hj,uj⟩ := read
    have jw : j ∈ᵐ w :=
      hj.elim (fun a => ms.2 i j (ms.1.domain a) a) (fun a => a.1.symm ▸ zf.zmem hw hz)
    obtain ⟨y,hy,uy⟩ := hd.pairTotal zf hw jw hx
    refine ⟨y,⟨hy.value,j,hj,hy⟩,?_⟩
    rintro k ⟨_,l,hl,p⟩
    obtain rfl := uj l hl
    exact uy k p
  obtain ⟨k,hk,un⟩ := iterTotal zf hw (zf.zmem hw hz) d tot hn
  exact ⟨k,⟨ms,hk⟩,fun j h => un j h.2⟩

end IU844
