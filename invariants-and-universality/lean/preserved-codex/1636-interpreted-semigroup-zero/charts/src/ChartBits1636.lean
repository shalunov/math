import ChartIndex1636

/-! Interleave all bits of an internal tuple, or recover the real on
one coordinate by taking a section of the coded real. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {E I X : Obj U}

def Interleaves {V : Ultra A} (E t y : Obj V) :=
  ∀ i m n, Edge E (opair i m) n → (BitAt t i m ↔ n ∈ y)

theorem SectionName.interleaves {E T Y : ∀ V : Ultra A, Obj V}
    (e : SectionName E) (t : SectionName T) (y : SectionName Y) :
    Local (fun V => Interleaves (E V) (T V) (Y V)) := by
  unfold Interleaves
  exact Local.all fun i => Local.all fun m => Local.all fun n =>
    (e.edge ((raw i).ordered (raw m)) (raw n)).imp
      ((t.bit (raw i) (raw m)).iff ((raw n).belongs y))

theorem interleave_exists (h : Inj E (product I (naturals U)) (naturals U)) (t : Obj U) :
    ∃ y ∈ reals U, Interleaves E t y := by
  obtain ⟨e,rfl⟩ := onto U E
  obtain ⟨a,rfl⟩ := onto U t
  let S (V : Ultra A) (n : Obj V) :=
    ∃ i m, Edge (obj V e) (opair i m) n ∧ BitAt (obj V a) i m
  have l (n : Name A) : Local (fun V => S V (obj V n)) := by
    unfold S
    open SectionName in
      exact Local.ex fun i => Local.ex fun m =>
        ((raw e).edge ((raw i).ordered (raw m)) (raw n)).and ((raw a).bit (raw i) (raw m))
  obtain ⟨y,hy⟩ := Local.cut (S := S) l (omegaName A)
  refine ⟨obj U y,(mem_power U ..).mpr (fun z hz => ((hy U z).mp hz).1),?_⟩
  intro i m n he
  rw [hy]
  refine ⟨fun b => ⟨(h.1.bounds he).2,_,_,he,b⟩,?_⟩
  rintro ⟨_,j,k,hk,b⟩
  obtain ⟨rfl,rfl⟩ := (opair_eq U).mp
    (h.2 _ (h.1.bounds he).1 _ (h.1.bounds hk).1 _ he hk)
  exact b

def Slice {V : Ultra A} (E y i r : Obj V) :=
  Cut (naturals V) r fun m => ∃ n ∈ y, Edge E (opair i m) n

theorem SectionName.slice {E Y I R : ∀ V : Ultra A, Obj V}
    (e : SectionName E) (y : SectionName Y) (i : SectionName I) (r : SectionName R) :
    Local (fun V => Slice (E V) (Y V) (I V) (R V)) := by
  unfold Slice
  exact nat.cutting r (P := fun V m => ∃ n ∈ Y V, Edge (E V) (opair (I V) m) n)
    (fun m => Local.ex fun n => ((raw n).belongs y).and (e.edge (i.ordered (raw m)) (raw n)))

theorem slice_exists (E y i : Obj U) : ∃ r ∈ reals U, Slice E y i r := by
  obtain ⟨e,rfl⟩ := onto U E
  obtain ⟨a,rfl⟩ := onto U y
  obtain ⟨j,rfl⟩ := onto U i
  obtain ⟨r,h⟩ := Local.cut (S := fun V m => ∃ n ∈ obj V a, Edge (obj V e) (opair (obj V j) m) n)
    (fun m => Local.ex fun n => ((SectionName.raw n).belongs (.raw a)).and
      ((SectionName.raw e).edge ((SectionName.raw j).ordered (.raw m)) (.raw n))) (omegaName A)
  exact ⟨_,(mem_power U ..).mpr (fun z hz => ((h U z).mp hz).1),h U⟩

theorem unweave_exists (h : Arr E (product I (naturals U)) (naturals U))
    (y : Obj U) : ∃ t, Arr t I (reals U) ∧ Interleaves E t y := by
  obtain ⟨e,rfl⟩ := onto U E
  obtain ⟨a,rfl⟩ := onto U y
  obtain ⟨t,s,g⟩ := Local.relation (Q := fun V i r => Slice (obj V e) (obj V a) i r)
    (fun i r => (SectionName.raw e).slice (.raw a) (.raw i) (.raw r)) U I (reals U)
  have ar : Arr t I (reals U) := by
    refine ⟨s,fun i hi => ?_⟩
    obtain ⟨r,hr,sl⟩ := slice_exists (obj U e) (obj U a) i
    exact ⟨r,⟨hr,(g ..).mpr ⟨hi,hr,sl⟩⟩,fun _ k =>
      ext U fun m => (((g ..).mp k.2).2.2 m).trans (sl m).symm⟩
  refine ⟨t,ar,fun i m n hn => ?_⟩
  obtain ⟨hi,hm⟩ := (pair_iff U ..).mp (h.bounds hn).1
  obtain ⟨r,_,er⟩ := ar.value hi
  rw [bit_at_value ar er,((g ..).mp er).2.2 m,and_iff_right hm]
  exact ⟨fun ⟨_,hk,ek⟩ => h.unique ek hn ▸ hk,fun k => ⟨_,k,hn⟩⟩
end IU.Model1636.Extension
