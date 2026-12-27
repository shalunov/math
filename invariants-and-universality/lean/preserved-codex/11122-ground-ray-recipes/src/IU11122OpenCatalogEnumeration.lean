import IU11122ClosedUnionTrace

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b S c g Q K H R A B L U e f t n m x y q p i l r : V.obj}

/-- Read the two rational codes at the given pair of indices.
Nonincreasing pairs contribute the genuine empty tag. -/
def CatalogEntry (V : ZFCModel.{0}) (f u a : V.obj) :=
  ∃ i j l r, u = V.ordered i j ∧ V.atPair f i l ∧ V.atPair f j r ∧
    ((LessQ V l r ∧ a = openPair V l r) ∨ (¬ LessQ V l r ∧ a = openPad V))

theorem dCatalogEntry (V : ZFCModel.{0}) (f u a : Nat) :
    V.D (fun z => CatalogEntry V (z f) (z u) (z a)) := by
  unfold CatalogEntry openPair openPad
  repeat' first | apply dLessQ | apply D.some | apply D.both | apply D.either |
    apply D.neg | apply D.atPair | apply lifteq | apply tOrdered |
    apply tEmpty | apply tOne | apply tIndex

/-- Use the checked enumeration of signed rationals, once, on both
coordinates of the internal countable square. -/
theorem open_catalog_enumeration (sq : ∀ q, V.mem q Q ↔ SignedQ V q)
    (cat : OpenCatalog V K) : Enumerated V K := by
  obtain ⟨Q₀,hq,f,mf,onto⟩ := signed_enumeration V
  have eq : Q₀ = Q := V.laws.ext _ _ fun q => (hq q).trans (sq q).symm
  subst Q₀
  obtain ⟨J,prod⟩ := V.cartesian V.omega V.omega
  have zero := V.laws.infinity.1.1
  have small := pair_count prod (V.refl_bound _) (V.refl_bound _)
  obtain ⟨d,md,od⟩ := onto_of_small small ⟨_,(prod _).mpr ⟨_,_,zero,zero,rfl⟩⟩
  obtain ⟨w,rel⟩ := V.relate J K (V.env f)
    (fun z => CatalogEntry V (z 2) (z 0) (z 1)) (dCatalogEntry V 5 0 1)
  change V.Rel J K w (CatalogEntry V f) at rel
  obtain ⟨a,ma,read⟩ := select rel (by
    intro u mu
    obtain ⟨i,j,mi,mj,rfl⟩ := (prod _).mp mu
    by_cases lt : LessQ V (V.app f i) (V.app f j)
    · exact ⟨_,pair_mem_open cat lt,i,j,_,_,rfl,(mf.2 _ mi).2,(mf.2 _ mj).2,.inl ⟨lt,rfl⟩⟩
    exact ⟨_,pad_mem cat,i,j,_,_,rfl,(mf.2 _ mi).2,(mf.2 _ mj).2,.inr ⟨lt,rfl⟩⟩)
  obtain ⟨e,me,atPos⟩ := compose_internal md ma
  have hit (i j) (mi : V.mem i V.omega) (mj : V.mem j V.omega) :
      ∃ n, V.mem n V.omega ∧
        ((LessQ V (V.app f i) (V.app f j) ∧ V.app e n = openPair V (V.app f i) (V.app f j)) ∨
          (¬ LessQ V (V.app f i) (V.app f j) ∧ V.app e n = openPad V)) := by
    have mem := (prod _).mpr ⟨i,j,mi,mj,rfl⟩
    obtain ⟨n,mn,en⟩ := od _ mem
    obtain ⟨i',j',l,r,pair,il,jr,val⟩ := read _ mem
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) pair
    refine ⟨n,mn,?_⟩
    rw [atPos n mn,en,map_at mf il,map_at mf jr]
    exact val
  refine ⟨e,me,?_⟩
  intro u mu
  rcases (cat _).mp mu with rfl|⟨l,r,rfl,lt⟩
  · obtain ⟨n,mn,entry⟩ := hit _ _ zero zero
    have h := (sq _).mp (mf.2 _ zero).1
    obtain ⟨_,rise⟩ := h.rise
    have no : ¬ LessQ V (V.app f V.empty) (V.app f V.empty) :=
      fun lt => rat_irrefl rise.valid.2.1 ((rise_order rise rise).mp (lessQ_iff.mp lt).2.2)
    exact ⟨n,mn,(entry.resolve_left (fun yes => no yes.1)).2⟩
  obtain ⟨hl,hr,_⟩ := lessQ_iff.mp lt
  obtain ⟨i,mi,ei⟩ := onto _ ((sq _).mpr hl)
  obtain ⟨j,mj,ej⟩ := onto _ ((sq _).mpr hr)
  obtain ⟨n,mn,entry⟩ := hit _ _ mi mj
  rw [ei,ej] at entry
  exact ⟨n,mn,(entry.resolve_right (fun no => no.1 lt)).2⟩

end
end IU11122
