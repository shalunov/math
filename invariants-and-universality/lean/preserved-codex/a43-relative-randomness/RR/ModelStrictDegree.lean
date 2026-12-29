import RR.ModelMassProgram
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {B X O R D E r : Real M} {p q : Op M} {g : Real M → Real M} {k : N M}

def certReader (e : N M) : Op M where
  live z :=
    let w := lo (hi z)
    let t := hi (hi z)
    lo w = lo t ∧ HaltCert (sample w) (cp e (lo z)) t
  need z := queries (lo (hi z))
  test := by
    simp only [HaltCert,lo_cp,hi_cp]
    exact (Check.eq ident.right.left.left ident.right.right.left).both
      ((Joint.table_check (O:=blank M) ident.right.left ident.right.right.left).both
        (Finite.rowPC ident.right.right.left (kon e) (ident.left.pair ident.right.right.right) (kon 0)))
  asks := queriesPC ident.right.left

theorem certReader_spec (e i : N M) (O : Real M) :
    Hits (certReader e) (Listing.graph O) i ↔ Halts O (cp e i) := by
  simp only [Hits,Fires,certReader,lo_cp,hi_cp,queries_spec]
  constructor
  · rintro ⟨z,⟨l,h,v⟩,t⟩
    have a : Agree (sample (lo z)) O (lo (hi z)) := by
      rw [← l]
      exact fun j y => (sample_mem _ _ y).trans (t _ y).symm
    exact ⟨hi z,(Joint.verified_local (t:=lo (hi z)) (a.mono (lo_le _))).mp h,by simpa only [lo_cp,hi_cp] using v⟩
  rintro ⟨z,h,v⟩
  refine ⟨cp (Cyl O (lo z)) z,?_⟩
  simp only [lo_cp,hi_cp]
  exact ⟨⟨by rw [Cyl,lo_tab],(Joint.verified_local (t:=lo z) ((agreeCyl (sample_mem (Cyl O (lo z)))).mono (lo_le _))).mp h,
    by simpa only [lo_cp,hi_cp] using v⟩,own _ _⟩

theorem scan_listing (h : Scans O X) : Listing.Below X (Listing.graph O) := by
  obtain ⟨e,v⟩ := scans_iff.mp h
  refine ⟨certReader e,?_⟩
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,listed,certReader_spec,← v]

theorem threshold_recovers {P : Real M → Prop} {U : Real M} {m b : N M}
    (h : Envelope P U k b m)
    (u : ∀ r, P r → Listing.run p (data R r) = B) : Listing.Below B R := by
  obtain ⟨t,w⟩ := conditioning_mask U m
  refine ⟨massTest p m t k b,?_⟩
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,listed,massTest_spec p R k b i w]
  have d : Region M (fun r => Hits p (data R r) i) :=
    fun r => hitsD p (dataD R r) (Num.const _)
  have v (r) (t : P r) : Hits p (data R r) i ↔ bit B i = 1 := by
    rw [← listed,u r t]
  constructor
  · intro y
    exact not_not.mp (fun z => visible_exclusive h y y (fun r e a _ => z ((v r e).mp a)))
  exact fun x => visible_cover h d (hits_open _ _ _) (fun r e => (v _ e).mpr x)

theorem erase_tape {P : Real M → Prop} (ad : AD M) (v : ¬Thin P k)
    (a : ∀ r, P r → Listing.Below B (data R r)) :
    Listing.Below B R := by
  let Q := fun i r => Listing.run (indexed i) (data R r) = B
  have d : ChoiceDef M Q := fun i r => eqD (indexedD i (dataD R r)) (RV.const _)
  have e : ∃ i, ¬Thin (Q i) (plus k (S i)) := by
    apply Classical.byContradiction
    intro bad
    apply v
    apply (thin_sum (k:=k) ad d (fun i => not_not.mp (fun y => bad ⟨i,y⟩))).sub
    intro r t
    obtain ⟨p,h⟩ := a r t
    obtain ⟨i,u⟩ := compile_op p
    exact ⟨i,(u _).trans h⟩
  obtain ⟨i,h⟩ := e
  obtain ⟨_,_,_,b⟩ := envelope (P:=Q i) (fun r => d (Num.const _) r) h
  exact threshold_recovers (p:=indexed i) b (fun _ => id)

/-- Both directions of strictness for the literal recovered record.
The input may have a different reduction on every successful tape. -/
theorem strict_record (ad : AD M) (h : ∀ x, ¬AllOpen D x → Names B q x)
    (e : ∀ x, ¬AllOpen E x → ¬AllOpen D x)
    (z : ∀ x, ¬AllOpen E x → TLe (name B q x) (g x) ∧ ¬TLe (g x) (name B q x))
    (s : Positive (fun x => ¬AllOpen E x ∧ Recovers g R x)) :
    Listing.Below B R ∧ ¬Listing.Below R B := by
  refine ⟨?_,higher_record h e z s⟩
  obtain ⟨k,v⟩ := s
  apply erase_tape ad v
  rintro x ⟨a,_,b⟩
  have w := (name_reads (h x (e _ a))).2.1
  have y := (z x a).1.trans (join_r x (g x))
  have t : Scans (join x (g x)) B := by
    obtain ⟨P,d,c⟩ := w
    exact ⟨P,Computes.trans y d,c⟩
  exact OpenMass.through (scan_listing t) b

end RR.Internal.Representation
