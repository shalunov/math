import Interval843
import Dyadic843
open IU842
noncomputable section
namespace IU843FO
universe u
variable {V : Type u} [S : L.Structure V] {z w X m i j x y r a b : V}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-- The strict dyadic test. Its witnesses are internal finite prefixes. -/
def Gate (w X m r t : V) :=
  ∃ i b u, N w i ∧ Upper X i r b ∧ G m b u ∧ ¬sub t u

variable (Z : ZF z w)
include Z

theorem gate_iff (lm : law z w (allY X) m) (r : V) (t : Mass Z) :
    Gate w X m r t.val ↔ ∃ i, N w i ∧ mass Z m (rightSet Z X i r) < t := by
  constructor
  · rintro ⟨i,b,u,ni,ub,bu,ne⟩
    have eq : b = rightSet Z X i r := Z.ext (fun a => (ub a).trans (right_mem Z _ _ _ a).symm)
    subst b
    rw [← Z.valMass lm bu] at ne
    exact ⟨i,ni,lt_of_not_ge ne⟩
  · rintro ⟨i,ni,lt⟩
    exact ⟨i,_,_,ni,right_mem Z _ _ _,Z.atMass lm (rc Z _ _ _),lt.not_ge⟩

theorem gate_open (lm : law z w (allY X) m) (t : Mass Z) :
    ∃ A, opens w X A ∧ ∀ r, e r A ↔ e r X ∧ Gate w X m r t.val := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨A,hA⟩ := Z.sep X (fun r => Gate w X m r t.val) (by fm)
  refine ⟨A,⟨fun _ h => ((hA _).mp h).1,?_⟩,hA⟩
  intro r hr
  obtain ⟨i,ni,v⟩ := (gate_iff Z lm _ t).mp ((hA _).mp hr).2
  refine ⟨i,ni,fun y hy ag => (hA _).mpr ⟨hy,(gate_iff Z lm _ t).mpr ⟨i,ni,?_⟩⟩⟩
  rwa [← (cut_pairs Z X ni ag).2]

theorem quantile_level (cantor : ∀ x, e x X ↔ sub x w) (pm : prob z w (allY X) X m)
    (t : Mass Z) (tp : 0 < t) (tu : t ≤ 1) (ni : N w i) :
    ∃ x, e x X ∧ mass Z m (leftSet Z X i x) < t ∧ t ≤ mass Z m (rightSet Z X i x) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨D,hd⟩ := Z.namedCuts
  obtain ⟨R,hR⟩ := Z.sep D (fun r => sub t.val r) (by fm)
  have iffR (s : Mass Z) : e s.val R ↔ t ≤ s :=
    (hR s.val).trans (and_iff_right ((hd _).mpr s.ok))
  obtain ⟨x,xc,hx⟩ := find_band Z cantor pm (mt (iffR 0).mp tp.not_ge) ((iffR _).mpr tu) ni
  rw [band_iff Z pm.1,iffR,iffR] at hx
  exact ⟨x,xc,lt_of_not_ge hx.1,hx.2⟩

theorem gate_mass (cantor : ∀ x, e x X ↔ sub x w) (pm : prob z w (allY X) X m)
    (fine : ∀ (i : NN Z) x a, e x X → cyl X i.val x a → mass Z m a ≤ i.fee)
    (t : Mass Z) (tu : t ≤ 1) (hA : ∀ r, e r a ↔ e r X ∧ Gate w X m r t.val) :
    mass Z m a = t := by
  have ax : sub a X := fun _ h => ((hA _).mp h).1
  by_cases zero : t = 0
  · have az : a = z := by
      apply Z.ext
      intro r
      refine iff_of_false ?_ (Z.empty r)
      intro h
      obtain ⟨i,_,v⟩ := (gate_iff Z pm.1 _ t).mp ((hA _).mp h).2
      exact v.not_ge (zero.le.trans (Mass.nn _))
    rw [az,Z.massZero pm.1,zero]
  have bound (i : NN Z) : mass Z m a ≤ t + i.fee ∧ t ≤ mass Z m a + i.fee := by
    obtain ⟨x,xc,lo,hi⟩ := quantile_level Z cantor pm t
      (lt_of_le_of_ne (Mass.nn _) (Ne.symm zero)) tu i.nat
    obtain ⟨b,cb⟩ := Z.cylExists X i.val x
    have l : sub (leftSet Z X i.val x) a := by
      intro r h
      obtain ⟨rx,p⟩ := (left_mem Z _ _ _ r).mp h
      exact (hA _).mpr ⟨rx,(gate_iff Z pm.1 r t).mpr ⟨i.val,i.nat,lt_of_le_of_lt
        (Z.massMono pm.1 (between Z X i.nat p) (lc Z _ _ _)) lo⟩⟩
    have u : sub a (rightSet Z X i.val x) := by
      intro r h
      obtain ⟨rx,v⟩ := (hA r).mp h
      obtain ⟨j,nj,lt⟩ := (gate_iff Z pm.1 _ t).mp v
      exact (right_mem Z _ _ _ r).mpr ⟨rx,fun p => lt.not_ge
        (hi.trans (Z.massMono pm.1 (prior_upper Z X i.nat nj p) (rc Z _ _ _)))⟩
    have p := Z.massMono pm.1 u (rc Z _ _ _)
    rw [← interval_mass Z pm.1 i.nat cb] at hi p
    exact ⟨p.trans (add_le_add lo.le (fine i x b xc cb)),
      hi.trans (add_le_add (Z.massMono pm.1 l ax) (fine i x b xc cb))⟩
  exact le_antisymm (NN.squeeze fun i => (bound i).1) (NN.squeeze fun i => (bound i).2)

omit Z in
theorem fine_coin {M : IU823FO.Model.{u}} {m : M.obj} (hm : Coin M m)
    (i : NN (sameZF M)) (x a : M.obj) (xc : M.mem x (C M)) (ca : cyl (C M) i.val x a) :
    mass (sameZF M) m a ≤ i.fee := by
  rw [fair_cyl hm (num i) xc ca]
  apply Mass.realLe
  change idx (1 : IU823FO.N M) * i.next ≤ 1 * idx (IU821FO.pow (num i))
  rw [idx1,one_mul,one_mul]
  have h := idx_mono (pow_large (num i))
  rw [idxS] at h
  exact h
end IU843FO
