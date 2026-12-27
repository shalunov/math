import TraceQueries1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

/-- One internal relation for every query within the supplied bounds.
The old position set may vary among internal subsets of X. -/
structure Answers (H : Hosts V) (C : Coding V O K Rl) (N : Clock O)
    (X J W : S.{u}) : Prop where
  inside : W ∈ V
  read : ∀ n ∈ O, ∀ P ∈ V, Normalize.sub P X → ∀ ord ∈ V, ∀ h ∈ J, ∀ arg ∈ V,
    ∀ y ∈ Rl, pairSet (request n P ord h arg) y ∈ W ↔ OnOrder H C N n P ord h arg y

theorem boundedAnswers (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (D₀ : DomainsOn V O Θ K) (H : Hosts V) (C : Coding V O K Rl) (N : Clock O)
    {X : S.{u}} (hx : X ∈ V) (hj : J ∈ V) : ∃ W, Answers H C N X J W := by
  obtain ⟨pos,hs,pow⟩ := c.power hx
  obtain ⟨b⟩ := bounds c C.omega hx
  obtain ⟨_,hr,r⟩ := c.prod C.omega hs
  obtain ⟨_,hf,f⟩ := c.prod hj D₀.argBox.graphsIn
  obtain ⟨_,hg,g⟩ := c.prod b.graphsIn hf
  obtain ⟨_,hq,q⟩ := c.prod hr hg
  have d : Relation c (Answer H C N) := answerD H C N c
  obtain ⟨W,hw,u⟩ := d.collect hq C.reals
  refine ⟨W,hw,?_⟩
  intro n hn P hp sub ord ho h hh arg ha y hy
  rw [memberPair u,answerIff H C N c (c.down C.omega hn) hp ho (c.down hj hh) ha
    (c.down C.reals hy)]
  refine ⟨fun p => p.2.2,fun p => ⟨?_,hy,p⟩⟩
  have bound := (b.power _ ho).mpr (graphBound p.1.1.1 (down n hn) sub b.product)
  exact (prodPair q).mpr
    ⟨(prodPair r).mpr ⟨hn,(pow _ hp).mpr (PSet.subset_iff.mpr sub)⟩,
      (prodPair g).mpr ⟨bound,(prodPair f).mpr
        ⟨hh,D₀.argBox.contains (down n hn) ha p.2.1⟩⟩⟩

variable {n P ord h arg t y W X : S.{u}} {keys : List S.{u}}

theorem Answers.output (r : Answers H C N X J W)
    (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O) (hj : J ∈ V)
    (q : Positions V N n P ord keys) (hp : P ∈ V) (sub : Normalize.sub P X)
    (hh : h ∈ J) (ht : t ∈ V) (ft : SetFunction P K t) (ha : arg ∈ V)
    (fg : SetFunction n K arg) (p : Reindexed n P K ord t arg) (hy : y ∈ Rl) :
    pairSet (request n P ord h arg) y ∈ W ↔ H.output C keys h t y := by
  have hn := (PSet.Mem.congr_left q.size).mpr (N.mem _)
  rw [r.read _ hn _ hp sub _ q.inside _ hh _ ha _ hy,OnOrder,
    rawOutputIff c down q hp (c.down hj hh) ht ft fg p,and_iff_right fg,and_iff_right q.order]

/-- Each valid query has an output, unique in the actual old real set. -/
theorem Answers.real (r : Answers H C N X J W)
    (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O) (hj : J ∈ V)
    (q : Positions V N n P ord keys) (hp : P ∈ V) (sub : Normalize.sub P X)
    (hh : h ∈ J) (ha : arg ∈ V) (fg : SetFunction n K arg) :
    ∃ y ∈ Rl, pairSet (request n P ord h arg) y ∈ W ∧
      ∀ z ∈ Rl, pairSet (request n P ord h arg) z ∈ W → y.Equiv z := by
  have hn := (PSet.Mem.congr_left q.size).mpr (N.mem _)
  obtain ⟨t,ht,ft,p⟩ := fromCanonical c (c.down C.omega hn) hp C.kappa q ha fg
  obtain ⟨y,hy,out⟩ := H.makeOutput C c
    (fun i hi => c.down hp ((q.cover down i).mpr ⟨i,hi,.refl _⟩)) (c.down hj hh) ht
  exact ⟨y,hy,(r.output c down hj q hp sub hh ht ft ha fg p hy).mpr out,
    fun z hz g => H.outputEq C c hy hz out ((r.output c down hj q hp sub hh ht ft ha fg p hz).mp g)⟩

end IU1795.Ordinary.Canonical
end
