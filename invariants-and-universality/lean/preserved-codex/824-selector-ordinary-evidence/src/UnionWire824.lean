import UnionCode824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
open IU16410
namespace Brief824.UnionCode
open Indexed
universe u
variable {M : Sets.{u}} (h : ZF M)
def wiring (L : Lists M) : Wire M := fun i j =>
   liftEdge h (two h) (four h) L.out i j ∨
   liftEdge h (three h) (four h) Eq i j ∨
   liftEdge h (four h) (zero h) L.X i j ∨
   liftEdge h (four h) (one h) L.Y i j ∨
   liftEdge h (four h) (three h) L.pos i j ∨
   liftEdge h (four h) (four h) L.neg i j

theorem wiring_in {L : Lists M} (s : stored L) : RelIn M (wiring h L) := by
  obtain ⟨a,b,c,d,e⟩ := s
  exact union h (tagged h _ _ e) (union h (tagged h _ _ (diag h))
    (union h (tagged h _ _ a) (union h (tagged h _ _ b)
      (union h (tagged h _ _ c) (tagged h _ _ d)))))

theorem wiring_wf {L : Lists M} (v : valid L) : WF M (wiring h L) := by
  apply wf_layout h v.1
  intro a i b j e
  simp only [wiring,lift_iff] at e
  unfold deps
  grind

theorem output_wires {L : Lists M} (i j : O M) :
    wiring h L (pair h (two h) i) j ↔ ∃ l, j = pair h (four h) l ∧ L.out i l := by
  obtain ⟨b,k,rfl⟩ := decompose h j
  have n := numbers h
  simp only [wiring,lift_iff,pair_eq]
  grind

theorem pos_wires {L : Lists M} (i j : O M) :
    wiring h L (pair h (three h) i) j ↔ j = pair h (four h) i := by
  obtain ⟨b,k,rfl⟩ := decompose h j
  have n := numbers h
  simp only [wiring,lift_iff,pair_eq]
  grind

theorem neg_wires {L : Lists M} (i b j : O M) :
    wiring h L (pair h (four h) i) (pair h b j) ↔
      (b = zero h ∧ L.X i j) ∨ (b = one h ∧ L.Y i j) ∨
      (b = three h ∧ L.pos i j) ∨ (b = four h ∧ L.neg i j) := by
  have n := numbers h
  simp only [wiring,lift_iff]
  grind

theorem leaves {p x y V : M.obj} (v : Circuit.correct M p x y V) (k : O M) :
    (Holds M V (pair h (zero h) k) ↔ onBit M x k) ∧
    (Holds M V (pair h (one h) k) ↔ onBit M y k) := by
  have z : M.mem M.empty M.two := h.zero_le (h.succ_nat h.zero_nat)
  have o : M.mem M.one M.two := (h.succ_iff ..).mpr (.inl rfl)
  have ne := h.zero_ne_one
  constructor
  · rw [Holds,v.2 _ _ _ (Indexed.index h (zero h) k)]
    change ((_ = _ ∧ _) ∨ (_ = _ ∧ _) ∨ (¬ _ ∧ _)) ↔ _
    simp only [zero,onBit]
    grind
  · rw [Holds,v.2 _ _ _ (Indexed.index h (one h) k)]
    change ((M.one = M.empty ∧ _) ∨ (M.one = M.one ∧ _) ∨ (¬ M.mem M.one M.two ∧ _)) ↔ _
    unfold onBit
    grind

theorem nor {p x y V : M.obj} {T : Wire M} (v : Circuit.correct M p x y V)
    (e : ∀ i j : O M, edge M p i.val j.val ↔ T i j) (a k : O M)
    (z : a ≠ zero h) (o : a ≠ one h) :
    Holds M V (pair h a k) ↔ ¬ ∃ j, T (pair h a k) j ∧ Holds M V j := by
  rw [Holds,v.2 _ _ _ (Indexed.index h a k)]
  have ez : a.val ≠ M.empty := fun t => z (Subtype.ext t)
  have eo : a.val ≠ M.one := fun t => o (Subtype.ext t)
  have nb := notbit h z o
  simp only [ez,eo,nb,false_and,false_or,not_false_eq_true,true_and]
  constructor
  · rintro u ⟨j,hj,vj⟩
    exact u _ ((e ..).mpr hj) vj
  · intro u l el vl
    let j : O M := ⟨l,v.1 l vl⟩
    exact u ⟨j,(e _ j).mp el,vl⟩

theorem emitted {p x y V : M.obj} (hp : code M p) (hx : real M x) (hy : real M y)
    (v : Circuit.correct M p x y V) (k : O M) :
    eval M p x y k.val ↔ Holds M V (pair h (two h) k) := by
  obtain ⟨W,_,u⟩ := Circuit.semantics h hp hx hy
  constructor
  · rintro ⟨U,t,sub,it,tt,g⟩
    have eq := (u U ⟨sub,g⟩).trans (u V v).symm
    have te := Address.index_unique h it (Indexed.index h (two h) k)
    unfold Holds
    rw [← eq,← te]
    exact tt
  · exact fun t => ⟨V,_,v.1,Indexed.index h (two h) k,t,v.2⟩
end Brief824.UnionCode
