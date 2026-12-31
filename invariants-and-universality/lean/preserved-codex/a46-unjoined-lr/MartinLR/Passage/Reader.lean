import MartinLR.Passage.Selection
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}
variable {f r y D₀ : Real M} {R : Γ → Real M}

def witnessAt (A : Real M) (e n t w : N M) :=
  w < t ∧ Level n w ∧ ∃ v, v < t ∧ IU8114.Finite.Verified A v ∧ IU8114.Finite.Row v e n w

def returnsBy (A : Real M) (e n t : N M) :=
  n ≤ t ∧ ∃ w, witnessAt A e n t w

def firstTime (A : Real M) (e n : N M) := minim (returnsBy A e n)
def firstWord (A : Real M) (e n : N M) := minim (witnessAt A e n (firstTime A e n))

theorem witnessD (r : RV A R) (e : N M) (n : Num A i) (t : Num A j) (w : Num A k) :
    D A (fun z => witnessAt (R z) e (i z) (j z) (k z)) := by
  let v := Num.norm (V.last A)
  exact (w.lt t).and ((levelD n w).and (D.exN ((v.lt t.up).and
    ((jointVerify r.up v).and (IU8114.Finite.rowD v (Num.const _) n.up w.up)))))

theorem returnsD (r : RV A R) (e : N M) (n : Num A i) (t : Num A j) :
    D A (fun z => returnsBy (R z) e (i z) (j z)) :=
  (n.le t).and (D.exN (witnessD r.up e n.up t.up (Num.norm (V.last A))))

theorem firstTimeD (r : RV A R) (e : N M) (n : Num A i) :
    Num A (fun z => firstTime (R z) e (i z)) :=
  minD (P:=fun z => returnsBy (R z) e (i z)) (returnsD r.up e n.up (Num.norm (V.last A)))

theorem firstWordD (r : RV A R) (e : N M) (n : Num A i) :
    Num A (fun z => firstWord (R z) e (i z)) :=
  minD (P:=fun z => witnessAt (R z) e (i z) (firstTime (R z) e (i z)))
    (witnessD r.up e n.up (firstTimeD r e n).up (Num.norm (V.last A)))

theorem witness_local (h : Agree X Y t) (e n w : N M) :
    witnessAt X e n t w → witnessAt Y e n t w := by
  rintro ⟨u,p,v,q,d,b⟩
  exact ⟨u,p,v,q,(Joint.verified_local (h.mono (ll (lo_le v) (.inr q)))).mp d,b⟩

theorem returns_local (h : Agree X Y t) (e n : N M) :
    returnsBy X e n t → returnsBy Y e n t := by
  rintro ⟨b,w,v⟩
  exact ⟨b,w,witness_local h _ _ _ v⟩

theorem time_spec (h : ∃ t, returnsBy X e n t) :
    Machine.Smallest (returnsBy X e n) (firstTime X e n) :=
  min_spec (fun t => returnsD (RV.const X) e (Num.const _) t) h

theorem word_spec (h : ∃ t, returnsBy X e n t) :
    Machine.Smallest (witnessAt X e n (firstTime X e n)) (firstWord X e n) :=
  min_spec (fun w => witnessD (RV.const X) e (Num.const _) (Num.const _) w) (time_spec h).1.2

theorem reader_local (u : ∃ t, returnsBy X e n t) (g : Agree X Y (firstTime X e n)) :
    (∃ t, returnsBy Y e n t) ∧ firstTime Y e n = firstTime X e n ∧
      firstWord Y e n = firstWord X e n := by
  have d := time_spec u
  have q := returns_local g e n d.1
  have v : ∃ t, returnsBy Y e n t := ⟨_,q⟩
  have y := time_spec v
  have s := (total _ _).resolve_right (fun k => y.2 _ k q)
  have z : firstTime Y e n = firstTime X e n := anti s
    ((total _ _).resolve_right (fun k => d.2 _ k
      (returns_local (fun i h => (g i (tll h s)).symm) _ _ y.1)))
  refine ⟨v,z,?_⟩
  unfold firstWord
  rw [z]
  exact congrArg minim (funext fun w => propext ⟨witness_local (fun i h => (g i h).symm) _ _ _,
    witness_local g _ _ _⟩)

/-- A concrete first-return stream. At stage t the verified computation
table and its output must have codes below t. In particular the table's
oracle queries are all within the t-bit information window. -/
def reader (f : Real M) (e : N M) : Return M where
  done n r := ∃ t, returnsBy (join f r) e n t
  time n r := firstTime (join f r) e n
  word n r := firstWord (join f r) e n
  runD := fun n r => D.exN (returnsD ((RV.const f).join r).up e n.up (Num.norm (V.last _)))
  timeD := fun n r => firstTimeD ((RV.const f).join r) e n
  wordD := fun n r => firstWordD ((RV.const f).join r) e n
  after := fun _ _ h => (time_spec h).1.1
  valid := fun _ _ h => (word_spec h).1.2.1
  first := fun _ _ _ h g =>
    reader_local h ((join_agree (fun _ _ => rfl) g).mono (leP _ _))

end MartinLR.Weighted
