import SignedTests1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c i x y z w q d e r p f g s J X A D : ZFSet.{u}}
    {P : Plain M a b c}

def EitherSign (P : Plain M a b c) (J i x y w p : ZFSet.{u}) (u : Prop) :=
  (u → EarlySign P J i x y w p true) ∧ (¬u → EarlySign P J i x y w p false)

def PairRule (P : Plain M a b c) (J i A D q d e r : ZFSet.{u}) :=
  ∀ x z, A = imageAtom x z → D ≠ banAtom z ∧ ∀ y w, D = imageAtom y w → x ∈ y →
    z ∈ d ∧ w ∈ d ∧ EitherSign P J i x y w (GData q d e r) (pair z w ∈ e)

def edgeBook (P : Plain M a b c) (J X : ZFSet.{u}) :=
  signedTests M c b (EarlyRow P J X true) (EarlyRow P J X false) X

theorem image_mem (l : x ∈ b) (k : z ∈ b) : imageAtom x z ∈ atoms b :=
  mem_union.mpr (.inl (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,pair_mem_prod.mpr ⟨l,k⟩⟩))

theorem ban_mem (h : z ∈ b) : banAtom z ∈ atoms b :=
  mem_union.mpr (.inr (pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,h⟩))

theorem image_in (h : imageAtom x z ∈ atoms b) : x ∈ b ∧ z ∈ b := by
  rcases mem_union.mp h with t|t
  · exact pair_mem_prod.mp (pair_mem_prod.mp t).2
  exact (zero_ne_one (mem_singleton.mp (pair_mem_prod.mp t).1)).elim

theorem Img.eq (h : Img M A x z) : A = imageAtom x z := by
  obtain ⟨_,_,rfl,rfl⟩ := h
  rfl

include B in
theorem is_img (bm : b ∈ M) (l : x ∈ b) (k : z ∈ b) : Img M (imageAtom x z) x z :=
  ⟨_,B.space.pairing (B.transitive bm l) (B.transitive bm k),rfl,rfl⟩

include B in
theorem raw_field (qm : q ∈ M) (dm : d ∈ M) (em : e ∈ M) (rm : r ∈ M) (k : FieldG) :
    GHas M k (GData q d e r) z ↔ z ∈ k.read d e r := by
  have u := B.space.pairing dm em
  refine ⟨?_,fun j => ⟨_,qm,_,dm,_,em,_,rm,⟨_,B.space.pairing u rm,_,u,rfl,rfl,rfl⟩,j⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,t,m⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj (partsG_eq t)
  exact m

include B in
theorem edge_book_in (bm : b ∈ M) (cm : c ∈ M) (jm : J ∈ M) (k : RawSpace P X)
    (h : Square M b) : edgeBook P J X ∈ M :=
  signed_tests_in B (atoms_size B h).1 bm cm (early_in B bm cm jm k true)
    (early_in B bm cm jm k false) k.mem


include B in
theorem Ground.unpair (h : pair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  have u := B.transitive h (mem_pair.mpr (.inr rfl))
  exact ⟨B.transitive u (mem_pair.mpr (.inl rfl)),B.transitive u (mem_pair.mpr (.inr rfl))⟩

include B in
theorem Ground.unpack (h : GData q d e r ∈ M) : q ∈ M ∧ d ∈ M ∧ e ∈ M ∧ r ∈ M := by
  obtain ⟨u,m⟩ := B.unpair h
  obtain ⟨l,t⟩ := B.unpair m
  exact ⟨u,(B.unpair l).1,(B.unpair l).2,t⟩

include B in
theorem edge_book_iff (bm : b ∈ M) (cm : c ∈ M) (k : RawSpace P X) :
    pair (pair (pair i A) D) (GData q d e r) ∈ edgeBook P J X ↔
      i ∈ c ∧ A ∈ atoms b ∧ D ∈ atoms b ∧ GData q d e r ∈ X ∧ PairRule P J i A D q d e r := by
  unfold edgeBook signedTests
  constructor
  · intro h
    obtain ⟨_,u,_,ic,_,a,_,b',_,_,rfl,eq,m⟩ := rel_mem.mp h
    obtain ⟨ab,rfl⟩ := pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ab
    obtain ⟨qm,dm,em,rm⟩ := B.unpack (B.transitive k.mem u)
    refine ⟨ic,a,b',u,?_⟩
    rintro x z rfl
    obtain ⟨l,t⟩ := image_in a
    obtain ⟨p,g⟩ := m _ l _ t (is_img B bm l t)
    refine ⟨p,?_⟩
    rintro y w rfl e
    obtain ⟨j,h⟩ := image_in b'
    obtain ⟨f,s,w'⟩ := g _ j _ h (is_img B bm j h) e
    have n := w' _ (B.space.pairing (B.transitive bm t) (B.transitive bm h)) rfl
    have a' := raw_field B (z := pair z w) qm dm em rm .edges
    exact ⟨(raw_field B qm dm em rm .vertices).mp f,(raw_field B qm dm em rm .vertices).mp s,
      fun x => (row_iff B bm cm ic l j h u).mp (n.1 (a'.mpr x)),
      fun x => (row_iff B bm cm ic l j h u).mp (n.2 (fun b => x (a'.mp b)))⟩
  rintro ⟨ic,a,b',u,t⟩
  obtain ⟨qm,dm,em,rm⟩ := B.unpack (B.transitive k.mem u)
  have am := B.transitive (atoms_in B.space bm (B.transitive B.nat omega_zero)) a
  refine rel_mem.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨ic,a⟩,b'⟩,u,_,ic,_,a,_,b',_,
    B.space.pairing (B.transitive cm ic) am,rfl,rfl,?_⟩
  intro x l z n o
  obtain ⟨p,f⟩ := t x z o.eq
  refine ⟨p,?_⟩
  intro y j w h a e
  obtain ⟨s,t,v⟩ := f y w a.eq e
  refine ⟨(raw_field B qm dm em rm .vertices).mpr s,(raw_field B qm dm em rm .vertices).mpr t,?_⟩
  rintro _ _ rfl
  have a' := raw_field B (z := pair z w) qm dm em rm .edges
  exact ⟨fun x => (row_iff B bm cm ic l j h u).mpr (v.1 (a'.mp x)),
    fun x => (row_iff B bm cm ic l j h u).mpr (v.2 (fun b => x (a'.mpr b)))⟩

end IU1634.Internal
