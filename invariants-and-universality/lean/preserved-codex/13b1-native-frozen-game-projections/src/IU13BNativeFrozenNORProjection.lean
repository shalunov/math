import IU13BNativeNORInclusion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
open IU13B2.Dyadic.InternalTree.Rise

variable {M : ZFCModel.{0}} {A I z B D L K R f x : M.obj}

def FrozenTest (M : ZFCModel.{0}) (A I z B D L K x : M.obj) (sign : Bool) (a b : M.obj) :=
  Valid M A L K I z B D a b ∧ SignedRoot M sign I b x z

/-- The exact specified codebook has one full original closed graph
relation whose predicate is the actual frozen syntax, not an opaque
set of previously evaluated real inputs. -/
theorem frozen_raw_relation (book : Codebook M A I z B D) (root : M.mem x A)
    (sign : Bool) :
    ∃ Y T, Baire M Y ∧ M.Rel (M.power M.omega) Y T (FrozenTest M A I z B D L K x sign) ∧
      Rank.Height.closed M Y T := by
  obtain ⟨Y,byr⟩ := M.map_space M.omega M.omega
  have rootD : ∀ i b x z : Nat, M.D (fun s => SignedRoot M sign (s i) (s b) (s x) (s z)) := by
    intro i b x z
    cases sign <;> simp only [SignedRoot, Bool.false_eq_true, ↓reduceIte] <;> unfold Read <;> int16410
  obtain ⟨T,r⟩ := M.relate (M.power M.omega) Y
    (push A (push L (push K (push I (push z (push B (push D (M.env x))))))))
    (fun s => FrozenTest M (s 2) (s 5) (s 6) (s 7) (s 8) (s 3) (s 4) (s 9) sign (s 0) (s 1))
    (by unfold FrozenTest
        apply ZFCModel.D.both
        · unfold Valid Clear Rejects Read
          int16410
        · apply rootD)
  change M.Rel (M.power M.omega) Y T (FrozenTest M A I z B D L K x sign) at r
  refine ⟨Y,T,byr,r,?_⟩
  intro a b ar bY missing
  have bm := (byr _).mp bY
  have eω := M.laws.infinity.1.1
  by_cases valid : Valid M A L K I z B D a b
  · have noRoot : ¬SignedRoot M sign I b x z :=
      fun p => missing ((r.2 _ _ ar bY).mpr ⟨valid,p⟩)
    let i := M.app I x
    have iw := (book.idx.2 _ root).1
    refine ⟨M.empty,M.succ i,eω,M.laws.infinity.1.2 _ iw,?_⟩
    intro a' b' ar' bY' _ p hit
    have read := read_near book (v := z) root ((M.mem_succ _ _).mpr (.inr rfl))
      bm ((byr _).mp bY') p
    have same : SignedRoot M sign I b x z ↔ SignedRoot M sign I b' x z := by
      cases sign
      · exact not_congr read
      · exact read
    exact noRoot (same.mpr ((r.2 _ _ ar' bY').mp hit).2)
  · obtain ⟨j,n,jw,nw,around⟩ := invalid_open book ar bm valid
    exact ⟨j,n,jw,nw,fun a' b' ar' bY' h p hit =>
      around _ _ ((byr _).mp bY') h p ((r.2 _ _ ar' bY').mp hit).1⟩

/-- In the receiving model, instantiate the IDENTICAL frozen circuit
syntax and codebook parameters. The closed graph is freshly cut on
the new model's reals and Baire tapes; it is not the check-image of
the old closed set. -/
theorem exact_frozen_projection_rebuild {E : ZFCModel.{0}} (e : Inclusion M E)
    (book : Codebook M A I z B D) (w : Circuit M A L R f) (root : M.mem x A)
    (sign : Bool) :
    ∃ Y T, Baire E Y ∧ Rank.Height.closed E Y T ∧
      E.Rel (E.power E.omega) Y T
        (FrozenTest E (e.j A) (e.j I) (e.j z) (e.j B) (e.j D) (e.j L) (e.j K) (e.j x) sign) ∧
      ∀ a, real E a → ((∃ b, E.mem b Y ∧ E.atPair T a b) ↔
        if sign then Lit E (e.j A) (e.j L) (e.j K) a (e.j x)
          else ¬Lit E (e.j A) (e.j L) (e.j K) a (e.j x)) := by
  have c := codebook_image e book
  have w' := circuit_image e w
  have h := (e.mem _ _).mpr root
  obtain ⟨Y,T,byr,rel,closed⟩ := frozen_raw_relation (L := e.j L) (K := e.j K) c h sign
  refine ⟨Y,T,byr,closed,rel,?_⟩
  intro a ar
  constructor
  · rintro ⟨b,bY,p⟩
    obtain ⟨v,sgn⟩ := (rel.2 _ _ ar bY).mp p
    have same := actual_certificate_reads_lit c w' ((byr _).mp bY) v _ h
    cases sign
    · exact (not_congr same).mp sgn
    · exact same.mp sgn
  · intro sgn
    obtain ⟨b,bm,valid,read⟩ := rebuilt_inclusion_certificate e book w ar
    have bY := (byr _).mpr bm
    refine ⟨b,bY,(rel.2 _ _ ar bY).mpr ⟨valid,?_⟩⟩
    cases sign
    · exact (not_congr (read _ h)).mpr sgn
    · exact (read _ h).mpr sgn

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
