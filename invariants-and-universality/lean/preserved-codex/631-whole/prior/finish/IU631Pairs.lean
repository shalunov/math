import IU631Rectangles
import IU632Chart
open IU823 IU631
open IU823FO (Model)
open IU631FO (Iso)
open ZFSet (pair)
open InvariantsUniversality.Chapter6
noncomputable section
namespace IU631Final
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
universe u v w
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
variable {α : Type v} {β : Type w} {A : Box Z α} {B : Box Z β}
variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ L} {n : ℕ}


open InternalJ
abbrev PairQ (Z : TransitiveZF L) := (Q Z).prod (Q Z)
def Hom (Z : TransitiveZF L) :=
  ∀ f : QuotM L × QuotM L → ℕ, Num (PairQ Z) f →
    ∃ S, Full (Q Z) S ∧ ∃ k, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → f (a,b) = k

theorem pairLaw (I : Iso M Z) (ad : IU823FO.AD M) : Hom Z := by
  rintro f ⟨g,hg,spec⟩
  let R (a b) := IU823FO.read M (I.inn hg) (M.ordered a b)
  let T (a b c d) := M.mem (R a b) (R c d)
  have test : RowTest M T := by
    intro Γ C a b c d u v w x
    exact ((IU823FO.V.const _).rd (u.ord v)).mem ((IU823FO.V.const _).rd (w.ord x))
  have val (a b) : I.out (R (qc I a) (qc I b)) = IU1082.nat (f (a,b)) := by
    rw [← I.lift]
    apply congrArg I.out
    apply I.readOut
    intro t
    rw [I.ordered,qo,qo,I.back,I.lift]
    exact spec (a,b) t
  obtain ⟨S,u,v,full,hu,hv,eq⟩ := row_swap ad test
  obtain ⟨a,rfl⟩ := ((QChart I).exact _).mp hu
  obtain ⟨b,rfl⟩ := ((QChart I).exact _).mp hv
  refine ⟨_,backJ I full,f (a,b),?_⟩
  intro x hx y hy ne
  have h := eq (qc I x) (qc I y) hx hy ((qj I).ne ne)
  change M.mem (R (qc I x) (qc I y)) (R (qc I a) (qc I b)) ↔
    M.mem (R (qc I a) (qc I b)) (R (qc I x) (qc I y)) at h
  rw [I.elem,I.elem,val,val,nat_mem,nat_mem] at h
  exact le_antisymm (le_of_not_gt fun l => (asymm l (h.mpr l)))
    (le_of_not_gt fun l => asymm l (h.mp l))

variable {S : Set (QuotM L)}

theorem other (I : Iso M Z) (s : Full (Q Z) S) (x : QuotM L) :
    ∃ y ∈ S, x ≠ y := by
  obtain ⟨R,r,h⟩ := fullJ I s
  obtain ⟨b,hb,n⟩ := full_other r (qc I x)
  obtain ⟨y,hy,rfl⟩ := (h _).mp hb
  exact ⟨y,hy,mt (congrArg _) n⟩

theorem imageFull {e : α → α} (ve : V A (fun x => A.c (e x)))
    {T : Set α} (et : Set.InjOn e T) (s : Full A T) :
    Full A (e '' T) := by
  obtain ⟨f,v,i,rfl⟩ := s
  refine ⟨e ∘ f,ve.comp (r:=f) v,fun x y h => i (et ⟨x,rfl⟩ ⟨y,rfl⟩ h),?_⟩
  ext t
  exact ⟨by rintro ⟨x,rfl⟩; exact ⟨_,⟨x,rfl⟩,rfl⟩,by rintro ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨x,rfl⟩⟩

theorem thin (hom : Hom Z) (s : Full (Q Z) S) {f : QuotM L × QuotM L → ℕ}
    (vf : Num (PairQ Z) f) :
    ∃ T ⊆ S, Full (Q Z) T ∧ ∃ k, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → f (a,b) = k := by
  obtain ⟨e,v,i,rfl⟩ := s
  obtain ⟨T,t,k,hk⟩ := hom _ (vf.comp (B:=PairQ Z) (f:=fun x => (e x.1,e x.2))
    ((v.up _).pairing (v.comp (r:=Prod.snd) (V.snd _ _))))
  refine ⟨e '' T,Set.image_subset_range _ _,imageFull (e:=e) v i.injOn t,k,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ n
  exact hk _ ha _ hb (mt (congrArg e) n)

theorem mono (I : Iso M Z) (hom : Hom Z) (s : Full (Q Z) S)
    {f : QuotM L → ℕ} (vf : Num (Q Z) f) :
    ∃ T ⊆ S, Full (Q Z) T ∧ ∃ k, ∀ a ∈ T, f a = k := by
  obtain ⟨T,u,t,k,hk⟩ := thin hom s (vf.comp (f:=Prod.fst) (V.fst _ (Q Z)))
  refine ⟨T,u,t,k,?_⟩
  intro a ha
  obtain ⟨b,hb,n⟩ := other I t a
  exact hk a ha b hb n

theorem whole (A : Box Z α) : Full A Set.univ :=
  ⟨id,V.self _,Function.injective_id,Set.range_id⟩

end IU631Final
