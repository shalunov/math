import RR.ModelStrictOffers
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {R : Real M} {a : Frame M} {T : Tower a} {i j k n p q : N M}

def ticket (T : Tower a) (i n k t : N M) :=
  only (cp (T.level n) (edgeKey (lo i) k t))

def request (T : Tower a) (i n k : N M) :=
  if sign i = 0 then if k = 0 then cp 0 0 else ticket T i n k 1
  else if k = pow n then cp 0 0 else ticket T i n k 0

def guardOffer (i n k : N M) :=
  if sign i = 0 then k < pow n else k = k

def writeOp (T : Tower a) : Op M where
  live z := testOffer (lo z) (lo (hi z)) (hi (hi z)) ∧
    guardOffer (lo z) (lo (hi z)) (hi (hi z))
  need z := request T (lo z) (lo (hi z)) (hi (hi z))
  test := by
    let i := ident (o:=Null M) |>.left
    let n := ident (o:=Null M) |>.right.left
    let k := ident (o:=Null M) |>.right.right
    have s := Check.eq i.right.right.right.right (kon 0)
    have p := i.right.right.right.left
    have d := shiftPC i.right.right.left n
    have c := shiftPC i.right.left n
    exact (Finite.selectPC s (Check.lt d ((shiftPC k p).add c))
      (Check.lt ((shiftPC k.succ p).add d) c)).both
        (Finite.selectPC s (Check.lt k (shiftPC (kon 1) n)) (Check.eq k k))
  asks := by
    let i := ident (o:=Null M) |>.left
    let n := ident (o:=Null M) |>.right.left
    let k := ident (o:=Null M) |>.right.right
    have t (j : N M) := onlyPC ((T.computes.ap n).pair ((i.left.pair k).pair (kon j)))
    exact i.right.right.right.right.ifz (k.ifz (kon _) (t 1))
      ((Check.eq k (shiftPC (kon 1) n)).choose (kon _) (t 0))

theorem ticket_spec (T : Tower a) (R : Real M) (i n k t : N M) :
    Shows (ticket T i n k t) (Listing.run (universal M) R) ↔ Edge T R n (lo i) k t := by
  rw [ticket,only_spec,listed,universal_iff]
  rfl

theorem request_spec (T : Tower a) (R : Real M) (i n k : N M) :
    guardOffer i n k ∧ Shows (request T i n k) (Listing.run (universal M) R) ↔
      offer T R i n k := by
  have e : Shows (cp 0 0) (Listing.run (universal M) R) := by
    intro j h
    rw [lo_cp] at h
    exact (lt0 _ h).elim
  by_cases s : sign i = 0
  · by_cases h : k = 0
    · subst k
      simp only [guardOffer,request,offer,s,ite_true,e,pow_pos,true_and,true_or]
    simp only [guardOffer,request,offer,s,ite_true,h,ite_false,ticket_spec,false_or]
  by_cases h : k = pow n
  · simp only [guardOffer,request,offer,s,ite_false,h,ite_true,e,true_and,true_or]
  simp only [guardOffer,request,offer,s,ite_false,h,ticket_spec,true_and,false_or]

theorem write_below (u : Good a R) (T : Tower a) : Below (record (points T R)) R := by
  refine ⟨OpenMass.chain (writeOp T) (universal M),?_⟩
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,OpenMass.chain_run,listed,strict_offers u T]
  simp only [Hits,Fires,writeOp,lo_cp,hi_cp,and_assoc,request_spec]
  exact ⟨fun ⟨w,s⟩ => ⟨lo w,hi w,s⟩,fun ⟨n,k,s⟩ =>
    ⟨cp n k,by rw [lo_cp,hi_cp]; exact s⟩⟩

/-- Positive recovery gives a strict affine representation in the
internal Hilbert cube, of exactly the same enumeration degree. -/
theorem continuous_record (ad : AD M) {g : Real M → Real M} {E : Real M}
    (h : Field (fun x => (g x).v))
    (s : Positive (fun x => ¬AllOpen E x ∧ Recovers g R x)) :
    ∃ f : Fn M, Brackets f ∧ Rounding.Cube f ∧ Coordinates (record f) ∧
      Below (record f) R ∧ Below R (record f) := by
  obtain ⟨a,v⟩ := frame ad h s
  obtain ⟨T⟩ := build a
  exact ⟨_,brackets v T,cube _ _,coordinates (brackets v T),write_below v T,read_below v T⟩

end RR.Internal.Representation
