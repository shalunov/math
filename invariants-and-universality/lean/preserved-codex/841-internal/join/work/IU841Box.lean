import IU841Paired
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}


open IU842 (mass cyl)
variable {P p t A B D U H J : M}
variable {h : d.Inputs K}

def Box (p t A i x U : M) := ∀ w, IU842.e w U ↔
  ∃ s r, IU842.G p w s ∧ IU842.G t w r ∧ IU842.e s A ∧ IU842.agrees i x r

theorem boxExists (z : d.ZF) (c : Paired z P p t) (A i x : M) : ∃ U, Box p t A i x U := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨U,eu⟩ := (zf842 z).sep P
    (fun w => ∃ s r, IU842.G p w s ∧ IU842.G t w r ∧ IU842.e s A ∧ IU842.agrees i x r) (by fm)
  exact ⟨U,fun w => (eu w).trans ⟨And.right,fun e =>
    ⟨(apTyped c.left.1 e.choose_spec.choose_spec.1).1,e⟩⟩⟩

theorem boxInside {z : d.ZF} (c : Paired z P p t) {i : M} (b : Box p t A i x U) : sub U P :=
  fun w e => (apTyped c.left.1 ((b w).mp e).choose_spec.choose_spec.1).1

theorem boxRead {z : d.ZF} (c : Paired z P p t) {i w : M} (b : Box p t A i x U)
    (ws : ap p w s) (wr : ap t w r) : E w U ↔ E s A ∧ IU842.agrees i x r := by
  refine (b w).trans ⟨?_,fun e => ⟨s,r,ws,wr,e⟩⟩
  rintro ⟨_,_,ws',wr',e⟩
  rw [apUnique c.left ws' ws,apUnique c.right wr' wr] at e
  exact e

theorem flipRight {z : d.ZF} (c : Paired z P p t) {i : NatI z}
    (flip : flips d (i+i).next.val f) {u v s' r' : M}
    (uv : ap f u v) (us : ap p u s) (ur : ap t u r) (vs : ap p v s') (vr : ap t v r') :
    s = s' ∧ IU842.agrees i.val r r' ∧ (E i.val r' ↔ ¬ E i.val r) := by
  refine ⟨subsetExt z c.space (apTyped c.left.1 us).2 (apTyped c.left.1 vs).2 ?_,?_,?_⟩
  · intro j
    have ne : (j+j).val ≠ (i+i).next.val := fun e =>
      noAdjacent z (addVal z i i) (addVal z j j) (e.symm ▸ (i+i).step)
    rw [c.evenBit _ _ us,c.evenBit _ _ vs,flip _ _ uv _ (j+j).nat]
    simp [ne]
  · intro k ki
    let j : NatI z := ⟨k,natSub z i.nat _ ki⟩
    have ne : (j+j).next.val ≠ (i+i).next.val := fun e =>
      (show j < i from ki).ne (oddInjective (NN.ext e))
    change E j.val r ↔ E j.val r'
    rw [c.oddBit _ _ ur,c.oddBit _ _ vr,flip _ _ uv _ (j+j).next.nat]
    simp [ne]
  · rw [c.oddBit _ _ ur,c.oddBit _ _ vr,flip _ _ uv _ (i+i).next.nat]
    simp

theorem boxHalf (c : Paired h.zf P p t) (lm : IU842.law d.z d.w (allY P) m)
    (fair : FairMass h P m) (i : NatI h.zf) (u : Box p t A i.val x U) (b : Box p t A i.next.val x B) :
    mass (zf842 h.zf) m B + mass (zf842 h.zf) m B = mass (zf842 h.zf) m U := by
  have z := zf842 h.zf
  obtain ⟨f,ff,flip⟩ := flipExists h.zf c.space (i+i).next.val
  have inv := flipInvariant h c.space lm fair ff flip
  have sub' : sub B U := by
    intro w wb
    obtain ⟨a,r,wa,wr,aa,br⟩ := (b w).mp wb
    exact (u w).mpr ⟨a,r,wa,wr,aa,br.restrict (fun _ e => (i.step _).mpr (.inl e))⟩
  have e (y : M) : IU842.agrees i.next.val x y ↔ IU842.agrees i.val x y ∧ (E i.val x ↔ E i.val y) :=
    ⟨fun r => ⟨r.restrict (fun _ t => (i.step _).mpr (.inl t)),r _ (NN.nextGt i)⟩,
     fun r j ji => ((i.step _).mp ji).elim (r.1 _) (fun t => t.symm ▸ r.2)⟩
  have other : IU842.inverseImage f B (z.remove U B) := by
    have key (w v : M) (wv : ap f w v) : E w (z.remove U B) ↔ E v B := by
      obtain ⟨s,⟨_,ws⟩,_⟩ := c.left.2 _ (apTyped ff.1 wv).1
      obtain ⟨r,⟨_,wr⟩,_⟩ := c.right.2 _ (apTyped ff.1 wv).1
      obtain ⟨s',⟨_,vs⟩,_⟩ := c.left.2 _ (apTyped ff.1 wv).2
      obtain ⟨r',⟨_,vr⟩,_⟩ := c.right.2 _ (apTyped ff.1 wv).2
      obtain ⟨eq,a,o⟩ := flipRight (i := i) c flip wv ws wr vs vr
      have same : IU842.agrees i.val x r' ↔ IU842.agrees i.val x r :=
        ⟨fun b => b.trans a.symm,fun b => b.trans a⟩
      rw [← eDef w _,z.remDef,eDef w U,eDef w B,boxRead c u ws wr,boxRead c b ws wr,
        boxRead c b vs vr,e,e,same,o,eq]
      tauto
    intro w
    constructor
    · intro e
      obtain ⟨v,⟨_,wv⟩,_⟩ := ff.2 w (boxInside c u _ (z.remSub U B _ e))
      exact ⟨v,wv,(key w v wv).mp e⟩
    · rintro ⟨v,wv,vb⟩
      exact (key w v wv).mpr vb
  have eq := pushMass h.zf lm lm inv (boxInside c b) other
  have sum := z.cutAlong lm (boxInside c u) B
  rw [z.meetFull sub',eq] at sum
  exact sum
end
end IU841.Link
