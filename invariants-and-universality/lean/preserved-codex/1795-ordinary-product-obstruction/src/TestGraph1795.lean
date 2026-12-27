import FaceInputs1795

/-! The full test incidence relation in V. Its first input is the
ordered pair of a host ordinal and one label below K. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 
variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {J F W table : S.{u}} {L : List S.{u}}

def Members (a b s : S.{u}) (r : S.{u} → S.{u} → Prop) :=
  (∀ z ∈ s, ∃ i ∈ a, ∃ j ∈ b, z.Equiv (pairSet i j)) ∧
  ∀ i ∈ a, ∀ j ∈ b, pairSet i j ∈ s ↔ r i j

theorem Relation.collect {a b : S.{u}} {r : S.{u} → S.{u} → Prop} (h : Relation c r)
    (ha : a ∈ V) (hb : b ∈ V) : ∃ s ∈ V, Members a b s r := by
  obtain ⟨s,hs,sp⟩ := c.prod ha hb
  obtain ⟨f,hf,fp⟩ := separate c hs (fun t => ∃ i ∈ a, ∃ j ∈ b,
    t.Equiv (pairSet i j) ∧ r i j) ((con c ha).some ((con c hb).some
      (((var c).wk.wk.eq ((var c).wk.pair (var c))).and (h (var c).wk (var c)))))
  refine ⟨f,hf,fun z hz => (sp _).mp ((fp _).mp hz).1,fun i hi j hj => ?_⟩
  rw [fp,sp]
  constructor
  · rintro ⟨_,u,_,v,_,eq,h'⟩
    obtain ⟨eu,ev⟩ := groundPair_inj eq
    exact (h.congr (c.down ha hi) (c.down hb hj) eu ev).mpr h'
  exact fun h' => ⟨⟨i,hi,j,hj,.refl _⟩,i,hi,j,hj,.refl _,h'⟩

namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)

def atTest (host a x : S.{u}) :=
  H.pt host x ∧ ∃ j ∈ K, ∃ s ∈ C.streams,
    C.label j s a ∧ H.test O K host j s ∧ H.accepts O K host j s x

theorem atTestD (hh : T c R h) (ha : T c R a) (hx : T c R x) :
    D c R (fun w => H.atTest C (h w) (a w) (x w)) :=
  (H.ptD hh hx).and ((con c C.kappa).some ((con c C.streamsIn).some
    ((C.labelD (var c).wk (var c) ha.wk.wk).and
      ((H.testD C hh.wk.wk (var c).wk (var c)).and
        (H.acceptsD C hh.wk.wk (var c).wk (var c) hx.wk.wk)))))

def testGraph (J f : S.{u}) :=
  f ∈ V ∧ ∀ h ∈ J, ∀ a ∈ K, ∀ x ∈ H.pool,
    pairSet (pairSet h a) x ∈ f ↔ H.atTest C h a x

theorem makeTests (c : Frame V m) (hj : J ∈ V) : ∃ f, H.testGraph C J f := by
  obtain ⟨p,hp,pr⟩ := c.prod hj C.kappa
  let rel (z x : S.{u}) := ∃ h ∈ J, ∃ a ∈ K, z.Equiv (pairSet h a) ∧ H.atTest C h a x
  have r : Relation c rel := fun u v =>
    (con c hj).some ((con c C.kappa).some
      ((u.wk.wk.eq ((var c).wk.pair (var c))).and
        (H.atTestD C (var c).wk (var c) v.wk.wk)))
  obtain ⟨f,hf,_,e⟩ := r.collect hp H.poolIn
  refine ⟨f,hf,fun h hh a ha x hx => ?_⟩
  rw [e _ ((pr _).mpr ⟨h,hh,a,ha,.refl _⟩) _ hx]
  constructor
  · rintro ⟨h',_,a',_,eq,u'⟩
    obtain ⟨eh,ea⟩ := groundPair_inj eq
    have rr : Relation c (fun h a => H.atTest C h a x) := fun u v =>
      H.atTestD C u v (con c (c.down H.poolIn hx))
    exact (rr.congr (c.down hj hh) (c.down C.kappa ha) eh ea).mpr u'
  exact fun v => ⟨_,hh,_,ha,.refl _,v⟩

theorem testLookup (c : Frame V m) {f h j s a x : S.{u}} (g : H.testGraph C J f)
    (hj : J ∈ V) (hh : h ∈ J) (hk : j ∈ K) (hs : s ∈ C.streams) (ha : a ∈ K)
    (lab : C.label j s a) (test : H.test O K h j s)
    (hx : x ∈ H.pool) (pt : H.pt h x) :
    pairSet (pairSet h a) x ∈ f ↔ H.accepts O K h j s x := by
  rw [g.2 _ hh _ ha _ hx]
  constructor
  · rintro ⟨_,k,hk',t,ht,l,_,u⟩
    obtain ⟨ek,et⟩ := C.recoverLabel c hk hk' hs ht ha lab l
    have r : Relation c (fun k t => H.accepts O K h k t x) :=
      fun w z => H.acceptsD C (con c (c.down hj hh)) w z (con c (c.down H.poolIn hx))
    exact (r.congr (c.down C.kappa hk) (c.down C.streamsIn hs) ek et).mpr u
  exact fun u => ⟨pt,j,hk,s,hs,lab,test,u⟩

end Hosts

end IU1795.Ordinary
end
