import IUGregoryNativeWFPartActualClosure

open Set Function
open scoped Classical

universe u v
namespace InvariantsUniversality.GregoryFragment

section Reindex
variable {D : Type u} {X : Type v} {R : D→D→Prop} {S : X→X→Prop}

/-- Transport the actual bounded language through one exact carrier
reindexing. The last bound witness is reindexed by the same map. -/
theorem DeltaFormula.realize_iff_of_membership_equiv (e : D≃X)
    (h : ∀ i j,R i j ↔ S (e i) (e j)) {n : ℕ} (q : DeltaFormula n) (t : Fin n→D) :
    q.realize R t ↔ q.realize S (e∘t) := by
  induction q with
  | equal i j => exact ⟨congrArg e,fun hh=>e.injective hh⟩
  | mem i j => exact h (t i) (t j)
  | neg q ih => exact not_congr (ih t)
  | and p q ihp ihq => exact and_congr (ihp t) (ihq t)
  | boundedExists j q ih =>
    have eSnoc (a : D) : e∘Fin.snoc t a=Fin.snoc (e∘t) (e a) := by
      funext i
      refine Fin.lastCases ?_ (fun k=>?_) i <;> simp [Function.comp_apply]
    constructor
    · rintro ⟨a,hmem,hq⟩
      exact ⟨e a,(h a (t j)).mp hmem,eSnoc a ▸ (ih _).mp hq⟩
    · rintro ⟨b,hm,hb⟩
      obtain ⟨a,rfl⟩ := e.surjective b
      exact ⟨a,(h a (t j)).mpr hm,(ih _).mpr ((eSnoc a).symm ▸ hb)⟩

theorem membership_equiv_transports_pair (e : D≃X)
    (h : ∀ i j,R i j ↔ S (e i) (e j))
    {p a b : D} (hp : ModelsSetPair R p a b) :
    ModelsSetPair S (e p) (e a) (e b) := by
  obtain ⟨s,t,hs,ht,hh⟩ := hp
  refine ⟨e s,e t,?_,?_,?_⟩
  · intro z
    obtain ⟨i,rfl⟩ := e.surjective z
    exact (h i s).symm.trans ((hs i).trans e.injective.eq_iff.symm)
  · intro z
    obtain ⟨i,rfl⟩ := e.surjective z
    exact (h i t).symm.trans ((ht i).trans (or_congr e.injective.eq_iff.symm e.injective.eq_iff.symm))
  · intro z
    obtain ⟨i,rfl⟩ := e.surjective z
    exact (h i p).symm.trans ((hh i).trans (or_congr e.injective.eq_iff.symm e.injective.eq_iff.symm))

theorem membership_equiv_transports_separation (e : D≃X)
    (h : ∀ i j,R i j ↔ S (e i) (e j)) (sep : SeparatesBoundedPredicates R) :
    SeparatesBoundedPredicates S := by
  intro n q t a
  let s := e.symm∘t
  have es : e∘s=t := by funext i; exact e.apply_symm_apply (t i)
  obtain ⟨a',rfl⟩ := e.surjective a
  obtain ⟨z,hz⟩ := sep n q s a'
  refine ⟨e z,fun b=>?_⟩
  obtain ⟨b',rfl⟩ := e.surjective b
  have eq : e∘Fin.snoc s b'=Fin.snoc t (e b') := by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_ ) i
    · simp [Function.comp_apply]
    · simpa [Function.comp_apply] using congrFun es j
  have sem := q.realize_iff_of_membership_equiv e h (Fin.snoc s b')
  rw [eq] at sem
  exact (h b' z).symm.trans ((hz b').trans (and_congr (h b' a') sem))

theorem membership_equiv_transports_collection (e : D≃X)
    (h : ∀ i j,R i j ↔ S (e i) (e j)) (coll : CollectsBoundedOverTuple R) :
    CollectsBoundedOverTuple S := by
  intro n q t a ht
  let s := e.symm∘t
  obtain ⟨a',rfl⟩ := e.surjective a
  have read (x y : D) : q.realize R (Fin.append s ![x,y]) ↔
      q.realize S (Fin.append t ![e x,e y]) := by
    have eq : e∘Fin.append s ![x,y]=Fin.append t ![e x,e y] := by
      funext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · simp [s,Function.comp_apply,Fin.append_left]
      · fin_cases j <;> simp [Function.comp_apply,Fin.append_right]
    rw [←eq]
    exact q.realize_iff_of_membership_equiv e h _
  have each (x : D) (hx : R x a') : ∃ y,q.realize R (Fin.append s ![x,y]) := by
    obtain ⟨y,hy⟩ := ht (e x) ((h x a').mp hx)
    obtain ⟨y',rfl⟩ := e.surjective y
    exact ⟨y',(read x y').mpr hy⟩
  obtain ⟨u,hu⟩ := coll n q s a' each
  refine ⟨e u,fun x hx=>?_⟩
  obtain ⟨x',rfl⟩ := e.surjective x
  obtain ⟨y,hy,hq⟩ := hu x' ((h x' a').mpr hx)
  exact ⟨e y,(h y u).mp hy,(read x' y).mp hq⟩

end Reindex
end InvariantsUniversality.GregoryFragment
