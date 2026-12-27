import IU631Pairs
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


abbrev XO (Z : TransitiveZF L) := X Z (omegaMem Z)
abbrev Point (L : U) := QuotM L × Tag omega

def index (a : Tag omega) : ℕ := (Ordinal.lt_omega0.mp a.property).choose
theorem index_eq (a : Tag omega) : numTag (index a) = a :=
  Subtype.ext (Ordinal.lt_omega0.mp a.property).choose_spec.symm
theorem indexInj : Function.Injective index :=
  Function.LeftInverse.injective index_eq
theorem term (Z : TransitiveZF L) (a : Tag omega) :
    IU1082.nat (index a) = (K Z (omegaMem Z)).c a :=
  congrArg (K Z (omegaMem Z)).c (index_eq a)

theorem omegaSlice (I : Iso M Z) (hom : Hom Z)
    {A : Set (Point L)} (ha : Full (XO Z) A) :
    ∃ a : Tag omega, ∃ S, Full (Q Z) S ∧ ∀ u ∈ S, (u,a) ∈ A := by
  obtain ⟨e,v,i,rfl⟩ := ha
  let T := K Z (omegaMem Z)
  let p (x : QuotM L) := (x,numTag 0)
  have vp : V (Q Z) (fun x => (XO Z).c (e (p x))) :=
    v.comp (r:=p) ((V.self _).pairing (V.const (T.mem _)))
  have vq := (V.fst (Q Z) T).comp (r:=fun x => e (p x)) vp
  have vt : Num (Q Z) (fun x => index (e (p x)).2) :=
    ((V.snd (Q Z) T).comp (r:=fun x => e (p x)) vp).congr fun _ => (term Z _).symm
  obtain ⟨S,_,s,k,hk⟩ := mono I hom (whole _) vt
  let f (x) := (e (p x)).1
  have inj : Set.InjOn f S := by
    intro x hx y hy eq
    exact congrArg Prod.fst (i (Prod.ext eq (indexInj ((hk x hx).trans (hk y hy).symm))))
  refine ⟨numTag k,_,imageFull (e:=f) vq inj s,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨p x,Prod.ext rfl (by rw [← hk x hx,index_eq])⟩

variable {S : Set (QuotM L)}
theorem pads (I : Iso M Z) (hom : Hom Z) (s : Full (Q Z) S) (k : ℕ) :
    ∃ (p : Fin k → QuotM L) (T : Set (QuotM L)), Function.Injective p ∧
    (∀ i, p i ∈ S) ∧ T ⊆ S ∧ Full (Q Z) T ∧ ∀ i, p i ∉ T := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0,S,fun i => Fin.elim0 i,fun i => Fin.elim0 i,Set.Subset.rfl,s,
      fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨p,T,ip,ps,u,t,nt⟩ := ih
    obtain ⟨x⟩ := qNonempty Z
    obtain ⟨a,at',_⟩ := other I t x
    have d : D (Q Z) (fun z => z = a) :=
      ((V.self _).eq (V.const ((Q Z).mem a))).congr fun _ => (qi Z).eq_iff
    obtain ⟨R,v,r,m,hm⟩ := mono I hom t (Num.ite d (Num.const 0) (Num.const 1))
    have na : a ∉ R := by
      intro h
      obtain ⟨b,hb,ne⟩ := other I r a
      have eq := (hm a h).trans (hm b hb).symm
      simp [ne.symm] at eq
    refine ⟨Fin.cons a p,R,?_,?_,v.trans u,r,?_⟩
    · intro i j
      have diff (l) : a ≠ p l := fun e => nt l (e ▸ at')
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [diff,Ne.symm (diff _),ip.eq_iff]
    · intro i
      cases i using Fin.cases
      · exact u at'
      · exact ps _
    · intro i
      cases i using Fin.cases
      · exact na
      · exact fun h => nt _ (v h)

theorem bounded {ι : Type} [Fintype ι] (hom : Hom Z) (s : Full (Q Z) S)
    (f : ι → QuotM L × QuotM L → ℕ) (vf : ∀ i, Num (PairQ Z) (f i)) :
    ∃ T ⊆ S, Full (Q Z) T ∧ ∃ k, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ i, f i (a,b) < k := by
  suffices ∀ F : Finset ι, ∃ T ⊆ S, Full (Q Z) T ∧ ∃ k,
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ i ∈ F, f i (a,b) < k by
    simpa using this Finset.univ
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨S,Set.Subset.rfl,s,0,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨T,u,t,k,hk⟩ := ih
    obtain ⟨R,v,r,m,hm⟩ := thin hom t (vf i)
    refine ⟨R,v.trans u,r,k+m+1,?_⟩
    intro a ha b hb ne j hj
    rcases Finset.mem_insert.mp hj with rfl|e
    · rw [hm a ha b hb ne]; omega
    · have := hk a (v ha) b (v hb) ne j e
      omega

end IU631Final
