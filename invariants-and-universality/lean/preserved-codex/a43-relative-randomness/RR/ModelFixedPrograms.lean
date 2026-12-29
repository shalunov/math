import RR.ModelRoundedExtraction
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x y : Γ → Real M}
variable {X Y R E : Real M} {k : N M} {g : Real M → Real M}

/-- Two null-oracle programs, returning the test result and query
word, can be replaced by a single certified listing. The run tables
are part of the certificate. Even malformed program indices define
an enumeration operator. -/
def indexed (e : N M) : Op M where
  live z :=
    let a := cp (lo z) (lo (hi z))
    let b := hi (hi z)
    let v := hi b
    (Finite.Verified (blank M) (lo v) ∧ Finite.Row (lo v) (lo e) a 0) ∧
    (Finite.Verified (blank M) (hi v) ∧ Finite.Row (hi v) (hi e) a (lo b))
  need z := lo (hi (hi z))
  test := by
    have a := ident (o:=Null M) |>.left.pair ident.right.left
    have b := ident (o:=Null M) |>.right.right
    exact ((Finite.verifiedPC (blank M) b.right.left).both
      (Finite.rowPC b.right.left (kon (lo e)) a (kon 0))).both
        ((Finite.verifiedPC (blank M) b.right.right).both
          (Finite.rowPC b.right.right (kon (hi e)) a b.left))
  asks := ident.right.right.left

theorem indexed_iff (e : N M) (X : Real M) (i : N M) :
    Hits (indexed e) X i ↔ ∃ a b, Finite.Out (blank M) (lo e) (cp i a) 0 ∧
      Finite.Out (blank M) (hi e) (cp i a) b ∧ Shows b X := by
  simp only [Hits,Fires,indexed,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,⟨l,w⟩,v⟩
    exact ⟨_,_,⟨_,l⟩,⟨_,w⟩,v⟩
  rintro ⟨a,b,⟨m,l⟩,⟨n,w⟩,v⟩
  exact ⟨cp a (cp b (cp m n)),by simp only [lo_cp,hi_cp]; exact ⟨⟨l,w⟩,v⟩⟩

theorem compile_op (p : Op M) : ∃ e, ∀ X, Listing.run (indexed e) X = Listing.run p X := by
  obtain ⟨a,h⟩ := Finite.compile (X:=blank M) p.test
  obtain ⟨b,u⟩ := Finite.compile (X:=blank M) p.asks
  refine ⟨cp a b,fun X => ?_⟩
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,listed,listed,indexed_iff]
  unfold Finite.Implements at h u
  simp only [lo_cp,hi_cp,h,u,zero_test]
  exact ⟨fun ⟨w,_,v,rfl,t⟩ => ⟨w,v,t⟩,fun ⟨w,v,t⟩ => ⟨w,_,v,rfl,t⟩⟩

theorem indexedD (a : Num A i) (v : RV A x) :
    RV A (fun z => Listing.run (indexed (i z)) (x z)) := by
  apply FnV.tape
  apply Num.cond
  · let w := Num.norm (V.last A)
    apply D.congr (p:=fun z => ∃ b c,
      Finite.Out (blank M) (lo (i z.1)) (cp (asN M z.2) b) 0 ∧
      Finite.Out (blank M) (hi (i z.1)) (cp (asN M z.2) b) c ∧ Shows c (x z.1))
    · apply D.exN
      apply D.exN
      let b := (Num.norm (V.last A.up)).up
      let c := Num.norm (V.last A.up.up)
      have l := w.up.up.cp b
      exact (Finite.outD (blank M) a.lo.up.up.up l (Num.const _)).and
        ((Finite.outD (blank M) a.hi.up.up.up l c).and (showsD c v.up.up.up))
    exact fun _ => (indexed_iff _ _ _).symm
  · exact Num.const _
  exact Num.const _

theorem eqD (a : RV A x) (b : RV A y) : D A (fun z => x z = y z) :=
  (a.v.eq b.v).congr fun _ => ⟨Real.ext,fun t => congrArg Real.v t⟩

def Fixed (g : Real M → Real M) (R E : Real M) (e : N M) (x : Real M) :=
  ¬AllOpen E x ∧ Listing.run (indexed (lo e)) (data R x) = visible g x ∧
    Listing.run (indexed (hi e)) (visible g x) = R

theorem fixedD (h : Field (fun x => (g x).v)) (R E : Real M) :
    ChoiceDef M (Fixed g R E) := by
  obtain ⟨G,d⟩ := h
  intro Γ A i x e r
  apply D.and (allOpenD (RV.const E) r).neg
  apply D.congr (p:=fun z => ∃ y : Real M, M.mem (M.ordered (x z).v y.v) G ∧
    Listing.run (indexed (lo (i z))) (data R (x z)) = Listing.graph (join (x z) y) ∧
    Listing.run (indexed (hi (i z))) (Listing.graph (join (x z) y)) = R)
  · apply D.exR
    let y := RV.view (V.last A)
    have a := graphD (r.up.join y)
    exact ((r.up.v.ord y.v).mem (V.const G)).and
      ((eqD (indexedD e.lo.up (dataD R r.up)) a).and (eqD (indexedD e.hi.up a) (RV.const _)))
  intro z
  constructor
  · rintro ⟨y,a,u,v⟩
    obtain ⟨t,b⟩ := (d _).mp a
    obtain ⟨a₁,a₂⟩ := op_inj b
    have q := Real.ext a₁
    subst t
    rw [Real.ext a₂] at u v
    exact ⟨u,v⟩
  exact fun s => ⟨g (x z),(d _).mpr ⟨_,rfl⟩,s⟩

theorem recover_iff (g : Real M → Real M) (R E x : Real M) :
    (¬AllOpen E x ∧ Recovers g R x) ↔ ∃ e, Fixed g R E e x := by
  constructor
  · rintro ⟨v,⟨q,l⟩,⟨p,r⟩⟩
    obtain ⟨i,a⟩ := compile_op p
    obtain ⟨j,b⟩ := compile_op q
    refine ⟨cp i j,v,?_⟩
    rw [lo_cp,hi_cp,a,b]
    exact ⟨r,l⟩
  rintro ⟨e,v,p,q⟩
  exact ⟨v,⟨_,q⟩,⟨_,p⟩⟩

theorem fixed_positive (ad : AD M) (h : Field (fun x => (g x).v))
    (a : ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k) :
    ∃ e, ¬Thin (Fixed g R E e) (plus k (S e)) := by
  apply Classical.byContradiction
  intro u
  exact a ((thin_sum (k:=k) ad (fixedD h R E)
    (fun i => not_not.mp (fun v => u ⟨i,v⟩))).sub (fun x s => (recover_iff _ _ _ _).mp s))

end RR.Internal.Representation
