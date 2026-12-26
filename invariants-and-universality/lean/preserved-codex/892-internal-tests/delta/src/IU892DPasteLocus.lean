import IU892DPasteFlatten

/-! Internal Baire pasting over the cylinder basis. All indices, words,
codes and subsets in this file belong to the same membership model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests.Paste
universe u
variable {M : Type u} [L.Structure M]
variable {w c W J A s b y i j k n x : M}

/-- A is meager in the cylinder of s. -/
def LocalThin (A s c w : M) : Prop :=
  ∃ b, MeagerIn b c w ∧ ∀ x, x ∈ₘ A → Sub s x → x ∈ₘ b

theorem dLocalThin {α : Type*} (A s c w : α) :
    D fun e : α → M => LocalThin (e A) (e s) (e c) (e w) := by
  unfold LocalThin
  apply D.ex; apply D.conj; apply D.MeagerIn
  apply D.all; apply D.imp; apply D.atom; apply D.imp; apply D.sub; apply D.atom

/-- The open locus of cylinders on which A is meager. -/
def Locus (o A c w : M) : Prop :=
  ∀ x, x ∈ₘ o ↔ x ∈ₘ c ∧ ∃ s, Word s w ∧ Sub s x ∧ LocalThin A s c w

theorem locus_open (Z : ZF M) (A c w : M) :
    ∃ o, Locus o A c w ∧ OpenIn o c w := by
  obtain ⟨o,ho⟩ := Z.cut c (fun e => ∃ s, Word s (e (param w)) ∧ Sub s (e arg) ∧
    LocalThin (e (param A)) s (e (param c)) (e (param w)))
    (by apply D.ex; apply D.conj; apply D.Word; apply D.conj; apply D.sub; apply dLocalThin)
  change ∀ x, x ∈ₘ o ↔ x ∈ₘ c ∧ ∃ s, Word s w ∧ Sub s x ∧ LocalThin A s c w at ho
  refine ⟨o,ho,fun x hx => ((ho x).mp hx).1,fun x hx => ?_⟩
  obtain ⟨_,s,hs,hsx,ht⟩ := (ho x).mp hx
  exact ⟨s,hs,hsx,fun y hy hsy => (ho y).mpr ⟨hy,s,hs,hsy,ht⟩⟩

/-- At each word index the chosen real must code a cover if the
cylinder has meager intersection with A. Else the empty cover works. -/
def Request (A J W c w i y : M) : Prop :=
  Valid J W y c w ∧ ∀ s, Get W i s → LocalThin A s c w →
    ∀ x, x ∈ₘ A → Sub s x → Inside J W y c w x

theorem dRequest {α : Type*} (A J W c w i y : α) :
    D fun e : α → M => Request (e A) (e J) (e W) (e c) (e w) (e i) (e y) := by
  unfold Request
  apply D.conj; apply dValid
  apply D.all; apply D.imp; apply D.Get; apply D.imp; apply dLocalThin
  apply D.all; apply D.imp; apply D.atom; apply D.imp; apply D.sub; apply dInside

theorem request_total (Z : ZF M) (hc : CantorSpace c w) (hW : ListsWords W w)
    (hJ : ListsPairs J w) (A : M) (hi : i ∈ₘ w) :
    ∃ y, y ∈ₘ c ∧ Request A J W c w i y := by
  obtain ⟨s,hs⟩ := hW.1.2.1 i hi
  by_cases h : LocalThin A s c w
  · obtain ⟨b,hb,hcov⟩ := h
    obtain ⟨y,hy,hvalid,he⟩ := real_cover Z hc hW hJ hb
    refine ⟨y,hy,hvalid,fun t ht _ x hx htx => ?_⟩
    have eq := hW.1.2.2 _ _ _ ht hs
    subst t
    exact he x (hcov x hx htx)
  · obtain ⟨z,_,hz⟩ := vacant Z c w
    obtain ⟨y,hy,hvalid,_⟩ := real_cover Z hc hW hJ hz
    refine ⟨y,hy,hvalid,fun t ht hthin => ?_⟩
    have eq := hW.1.2.2 _ _ _ ht hs
    subst t
    exact (h hthin).elim

/-- The meager exceptions in all cylinders of the open locus fit into
one internal meager set. The selected sequence is obtained by AD. -/
theorem locus_exception (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hW : ListsWords W w) (hJ : ListsPairs J w) {o : M} (ho : Locus o A c w) :
    ∃ m, MeagerIn m c w ∧ ∀ x, x ∈ₘ o → x ∈ₘ A → x ∈ₘ m := by
  obtain ⟨p,hp⟩ := Z.product w c
  obtain ⟨r,_,hr⟩ := Z.relation hp (fun e =>
    Request (e (par A)) (e (par J)) (e (par W)) (e (par c)) (e (par w)) (e fstV) (e sndV))
    (by apply dRequest)
  change ∀ i y, Get r i y ↔ i ∈ₘ w ∧ y ∈ₘ c ∧ Request A J W c w i y at hr
  obtain ⟨g,hg,he⟩ := choose_reals Z hw ad hc (A := r) (by
    intro i hi
    obtain ⟨y,hy,hreq⟩ := request_total Z hc hW hJ A hi
    exact ⟨y,hy,(hr i y).mpr ⟨hi,hy,hreq⟩⟩)
  have hreq (i y : M) (h : Get g i y) : Request A J W c w i y :=
    ((hr i y).mp (he i y h)).2.2
  obtain ⟨m,hm,hcov⟩ := flatten Z hJ hg (fun i y h => (hreq i y h).1)
  refine ⟨m,hm,fun x hx hA => ?_⟩
  obtain ⟨_,s,hs,hsub,hthin⟩ := (ho x).mp hx
  obtain ⟨i,hi⟩ := (hW.2 s).mpr hs
  obtain ⟨y,hy⟩ := hg.total (hW.1.domain hi)
  exact hcov i y hy x ((hreq i y hy).2 s hi hthin x hA hsub)

#check locus_exception
#print axioms dLocalThin
#print axioms locus_open
#print axioms dRequest
#print axioms request_total
#print axioms locus_exception
end IU.SmallTests.Paste
