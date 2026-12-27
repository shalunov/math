import SimultaneousBases1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Weight
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary IU1795.Ordinary.Normalize
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
variable {F I T Z X U P Q E H a b i j t r f β τ : S.{u}} {N : Clock O}
variable {d : Raw.{u}}

/-- The library cardinal comparison uses a partial surjection. Internal
uniformization yields a literal injection in the reverse direction. -/
theorem injection_iff (c : Frame V m) (ac : InternalChoice V) (hu : U ∈ V) (hk : K ∈ V) :
    SetAtMost V U K ↔ ∃ f ∈ V, Injection U K f := by
  constructor
  · rintro ⟨f,hf,det,onto⟩
    have d : Relation c (fun a i => pairSet i a ∈ f) :=
      fun a i => (con c hf).edge i a
    obtain ⟨r,hr,p⟩ := d.collect hu hk
    have total (a) (ha : a ∈ U) : ∃ i ∈ K, pairSet a i ∈ r := by
      obtain ⟨_,hi,e⟩ := onto _ ha
      exact ⟨_,hi,(p.2 _ ha _ hi).mpr e⟩
    obtain ⟨g,hg,fn,s⟩ := ac hu hk hr p.1 total
    exact ⟨g,hg,fn,fun _ hi _ hx _ hy x y =>
      det _ hi _ hx _ hy ((p.2 _ hx _ hi).mp (PSet.subset_iff.mp s x))
        ((p.2 _ hy _ hi).mp (PSet.subset_iff.mp s y))⟩
  rintro ⟨f,hf,q,inj⟩
  have d : Relation c (fun i a => pairSet a i ∈ f) :=
    fun i a => (con c hf).edge a i
  obtain ⟨r,hr,p⟩ := d.collect hk hu
  refine ⟨r,hr,fun _ hi _ hx _ hy x y =>
    inj _ hi _ hx _ hy ((p.2 _ hi _ hx).mp x) ((p.2 _ hi _ hy).mp y),fun a ha => ?_⟩
  obtain ⟨_,hi,e⟩ := (q.2 _ ha).1
  exact ⟨_,hi,(p.2 _ hi _ ha).mpr e⟩

theorem weight_iff (c : Frame V m) (ac : InternalChoice V) (hk : K ∈ V) :
    SmallWeight V τ K ↔ ∃ U ∈ V, BaseFor τ U ∧ SetAtMost V U K := by
  constructor
  · rintro ⟨_,hu,_,hf,b,q⟩
    exact ⟨_,hu,b,(injection_iff c ac hu hk).mpr ⟨_,hf,q⟩⟩
  rintro ⟨_,hu,b,q⟩
  obtain ⟨_,hf,l⟩ := (injection_iff c ac hu hk).mp q
  exact ⟨_,hu,_,hf,b,l⟩

def Enumerates (V I T E : S.{u}) :=
  E ∈ V ∧ SetFunction I T E ∧ ∀ t ∈ T, ∃ i ∈ I, pairSet i t ∈ E

def shorter (V T P : S.{u}) := ∃ J ∈ P, SetAtMost V T J

/-- Nonempty families may repeat a row at unused ordinals. For the
empty family take the empty ordinal and the empty graph. -/
theorem enumerate {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    (c : Frame V m) (ord : PresentedOrdinal P ι) (hp : P ∈ V) (ht : T ∈ V)
    (h : shorter V T P) : ∃ I ∈ P, ∃ E, Enumerates V I T E := by
  obtain ⟨J,hj,f,hf,det,onto⟩ := h
  by_cases ne : ∃ x, x ∈ T
  · obtain ⟨x,hx⟩ := ne
    let r (i a : S.{u}) := pairSet i a ∈ f ∨ a.Equiv x ∧ ¬∃ b ∈ T, pairSet i b ∈ f
    have d : Relation c r := fun i a => ((con c hf).edge i a).or
      ((a.eq (con c (c.down ht hx))).and ((con c ht).some ((con c hf).edge i.wk (var c))).neg)
    have tot : MapsTo J T r := by
      intro i hi
      constructor
      · by_cases e : ∃ b ∈ T, pairSet i b ∈ f
        · obtain ⟨_,u,v⟩ := e
          exact ⟨_,u,.inl v⟩
        exact ⟨x,hx,.inr ⟨.refl _,e⟩⟩
      rintro a ha b hb (u | ⟨u,v⟩) (p | ⟨p,q⟩)
      · exact det _ hi _ ha _ hb u p
      · exact (q ⟨_,ha,u⟩).elim
      · exact (v ⟨_,hb,p⟩).elim
      exact u.trans p.symm
    obtain ⟨_,he,k⟩ := d.graph (c.down hp hj) ht tot
    refine ⟨_,hj,_,he,k.1,fun t h => ?_⟩
    obtain ⟨_,hi,e⟩ := onto t h
    exact ⟨_,hi,(k.2 _ hi _ h).mpr (.inl e)⟩
  obtain ⟨v,mem,lt,_⟩ := ord
  obtain ⟨j,_⟩ := (mem _).mp hj
  have n : (Set.univ : Set ι).Nonempty := ⟨j,trivial⟩
  have empty : T.Equiv (v (wellFounded_lt.min _ n)) := by
    apply PSet.Mem.ext
    intro x
    refine ⟨fun t => (ne ⟨x,t⟩).elim,fun t => ?_⟩
    obtain ⟨i,q,_⟩ := (lt x _).mp t
    exact (wellFounded_lt.not_lt_min _ (Set.mem_univ i) q).elim
  exact ⟨T,(mem _).mpr ⟨_,empty⟩,T,ht,⟨fun x a => (ne ⟨x,a⟩).elim,
    fun x a => (ne ⟨x,a⟩).elim⟩,fun x a => (ne ⟨x,a⟩).elim⟩

end IU1795.Ordinary.Weight
end
