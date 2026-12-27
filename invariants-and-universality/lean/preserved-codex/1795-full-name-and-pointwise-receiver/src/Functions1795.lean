import Value1795

/-! The whole function object at one coordinate. Graphs have no
extraneous pairs, even off the domain used to read the decoder. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}
variable {A C F a b z : Obj Ω}

structure Mapping (w : Ω) (A C F : Obj Ω) : Prop where
  pairs : ∀ z, Holds w z F → ∃ a b, (Holds w a A ∧ Holds w b C) ∧ EqAt w z (pair a b)
  total : ∀ a, Holds w a A → ∃ b, Holds w b C ∧ Edge w F a b
  unique : ∀ a, Holds w a A → ∀ b c, Edge w F a b → Edge w F a c → EqAt w b c

theorem spaceAt : Holds w F (space A C) ↔ Mapping w A C F := by
  unfold Holds
  rw [space,mem_cut _ _ (functional_congr A C),mem_powers,meetAt,subsetAt]
  simp only [Holds,mem_product,infAt,supAt,meetAt,functional,Set.mem_himp_iff]
  constructor
  · intro h
    exact ⟨h.1,fun a ha => (h.2 a ha).1,fun a ha b c p q => (h.2 a ha).2 b c ⟨p,q⟩⟩
  · intro h
    exact ⟨h.pairs,fun a ha => ⟨h.total a ha,fun b c p => h.unique a ha b c p.1 p.2⟩⟩

namespace Code
variable (r : Code w A X) (s : Code w C Y)

def encode (f : X → Y) : Obj Ω :=
  .sup X (fun x => pair (r.put x) (s.put (f x))) (fun _ => ⊤)

theorem encoded (f : X → Y) (z : Obj Ω) :
    Holds w z (r.encode s f) ↔ ∃ x, EqAt w z (pair (r.put x) (s.put (f x))) := by
  change w ∈ (⨆ x, (⊤ : Set Ω) ⊓ beq z (pair (r.put x) (s.put (f x)))) ↔ _
  simp only [top_inf_eq,supAt,EqAt]

theorem applyAt (f : X → Y) (x : X) : Edge w (r.encode s f) (r.put x) (s.put (f x)) :=
  (r.encoded s f _).mpr ⟨x,.refl _⟩

theorem typedGraph (f : X → Y) : Mapping w A C (r.encode s f) := by
  constructor
  · intro z hz
    obtain ⟨x,h⟩ := (r.encoded s f z).mp hz
    exact ⟨_,_,⟨r.typed x,s.typed (f x)⟩,h⟩
  · intro a ha
    obtain ⟨x,hx⟩ := r.cover a ha
    exact ⟨_,s.typed (f x),(r.applyAt s f x).move hx.symm (.refl _) (.refl _)⟩
  · intro a _ b c hb hc
    obtain ⟨x,hx⟩ := (r.encoded s f _).mp hb
    obtain ⟨y,hy⟩ := (r.encoded s f _).mp hc
    obtain rfl := r.inj (hx.pair.1.symm.trans hy.pair.1)
    exact hx.pair.2.trans hy.pair.2.symm

theorem represented (h : Mapping w A C F) :
    ∃ f, EqAt w F (r.encode s f) := by
  have point (x : X) : ∃ y, Edge w F (r.put x) (s.put y) := by
    obtain ⟨b,hb,e⟩ := h.total _ (r.typed x)
    obtain ⟨y,hy⟩ := s.cover b hb
    exact ⟨y,e.move (.refl _) hy (.refl _)⟩
  choose f hf using point
  refine ⟨f,(equalAt _ _).mpr fun z => Iff.trans ?_ (r.encoded s f z).symm⟩
  constructor
  · intro hz
    obtain ⟨a,b,⟨ha,_⟩,e⟩ := h.pairs z hz
    obtain ⟨x,hx⟩ := r.cover a ha
    have eb : EqAt w b (s.put (f x)) := h.unique _ ha _ _
      (hz.move e (.refl _)) ((hf x).move hx.symm (.refl _) (.refl _))
    refine ⟨x,e.trans ?_⟩
    unfold EqAt
    rw [canonicalPair_beq_eq]
    exact ⟨hx,eb⟩
  · rintro ⟨x,hx⟩
    exact Holds.move (hf x) hx.symm (.refl _)

def arrow : Code w (space A C) (X → Y) where
  put := r.encode s
  typed f := spaceAt.mpr (r.typedGraph s f)
  inj := by
    intro f g e
    funext x
    exact s.inj ((r.typedGraph s g).unique _ (r.typed x) _ _
      ((r.applyAt s f x).move (.refl _) (.refl _) e) (r.applyAt s g x))
  cover _ h := r.represented s (spaceAt.mp h)

theorem read {f : X → Y} {x : X} {y : Y}
    (e : EqAt w F ((r.arrow s).put f)) (ha : EqAt w a (r.put x)) (hb : EqAt w b (s.put y)) :
    Edge w F a b ↔ f x = y := by
  constructor
  · intro v
    exact s.inj ((r.typedGraph s f).unique _ (r.typed x) _ _
      (r.applyAt s f x) (v.move ha hb e))
  · rintro rfl
    exact (r.applyAt s f x).move ha.symm hb.symm e.symm

end Code
end IU1795.Full
