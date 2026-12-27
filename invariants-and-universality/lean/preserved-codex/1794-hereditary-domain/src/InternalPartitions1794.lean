import PartitionSupport1794

/-! Partitions of unity on the exact Boolean presentation. The entire matrix
of determining conditions is in the ground, including for newly added functions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

variable {t f : Obj.{u}} {Y : Type (u+1)} {v : Y → Obj.{u}}

structure Enumeration (b : Obj.{u}) (v : Y → Obj.{u}) : Prop where
  all : ∀ y, y ∈ b ↔ ∃ i, y.Equiv (v i)
  inj : ∀ i j, (v i).Equiv (v j) → i = j

theorem Enumeration.inside (w : Enumeration b v) (i : Y) : v i ∈ b :=
  (w.all _).mpr ⟨i,.refl _⟩

def piece (e : Presentation P B) (k : P → Obj.{u}) (t x y : Obj.{u}) : B :=
  ⨆ p : {p : P // tag3 x y (k p) ∈ t}, e.image p.val

theorem Decision.partition (h : Decision a b g t f k) (d : DenseImages e) (ref : Reflects e)
    (w : Enumeration b v) (hx : x ∈ a) :
    ∃ i : IU1632.Index B Y, ∀ j, i.piece j = piece e k t x (v j) := by
  refine ⟨⟨fun j => piece e k t x (v j),?_,?_⟩,fun _ => rfl⟩
  · apply top_unique
    apply d.below
    intro p _
    apply below_iff.mpr
    intro q _
    obtain ⟨y,hy,r,rq,m⟩ := h.dense _ hx q
    obtain ⟨j,ej⟩ := (w.all _).mp hy
    have hr : tag3 x (v j) (k r) ∈ t :=
      (PSet.Mem.congr_left (pairSet_congr (pairSet_congr (.refl _) ej) (.refl _))).mp m
    exact ⟨_,rq,le_iSup_of_le j (le_iSup_of_le ⟨r,hr⟩ le_rfl)⟩
  · intro i j hij
    apply disjoint_iff_inf_le.mpr
    apply d.below
    intro p hp
    have pick {y : Obj.{u}} {p : P} (hy : y ∈ b) (hp : e.image p ≤ piece e k t x y) :
        ∃ s ≤ p, tag3 x y (k s) ∈ t := by
      obtain ⟨r,q,qp,qr⟩ := pick_sup
        (fun r : {r : P // tag3 x y (k r) ∈ t} => e.image r.val) hp
      exact ⟨q,qp,h.down x hx y hy r.val q (ref _ _ qr) r.property⟩
    obtain ⟨q,qp,iq⟩ := pick (w.inside i) (hp.trans inf_le_left)
    obtain ⟨r,rq,jr⟩ := pick (w.inside j) ((e.mono qp).trans (hp.trans inf_le_right))
    exact (hij (w.inj _ _ (h.unique _ hx r _ (w.inside i) _ (w.inside j)
      (h.down _ hx _ (w.inside i) _ _ rq iq) jr))).elim

theorem Context.partitions (l : Context V C R g e k) (d : DenseImages e) (c : Collection V)
    (ha : a ∈ V) (hb : b ∈ V) (w : Enumeration b v) (j₀ : Y)
    (hf : f ∈ byNames V C g) (fn : SetFunction a b f) :
    ∃ t ∈ V, Decision a b g t f k ∧ ∀ x ∈ a, ∃ i : IU1632.Index B Y,
      (∀ j, i.piece j = piece e k t x (v j)) ∧
      ∀ j, selected e k g (i.piece j) ↔ pairSet x (v j) ∈ f := by
  obtain ⟨t,ht,h⟩ := l.decision c ha hb (w.inside j₀) hf fn
  refine ⟨_,ht,h,fun x hx => ?_⟩
  obtain ⟨i,r⟩ := h.partition d l.ref w hx
  have hit (j) (hj : pairSet x (v j) ∈ f) : selected e k g (i.piece j) := by
    obtain ⟨q,hq,m⟩ := (h.read _ hx _ (w.inside j)).mp hj
    rw [r]
    exact ⟨_,hq,le_iSup_of_le ⟨q,m⟩ le_rfl⟩
  refine ⟨i,r,fun j => ⟨fun hj => ?_,hit j⟩⟩
  obtain ⟨y,hy,he⟩ := (fn.2 _ hx).1
  obtain ⟨s,es⟩ := (w.all _).mp hy
  have hs := (PSet.Mem.congr_left (pairSet_congr (.refl x) es) (w := f)).mp he
  by_cases u : j = s
  · exact u.symm ▸ hs
  obtain ⟨p,_,hp⟩ := (l.hit_inf _ _).mpr ⟨hj,hit s hs⟩
  exact ((e.pos p).not_ge (hp.trans (disjoint_iff_inf_le.mp (i.apart u)))).elim

end IU1794.Extension.Internal.Ordinary.Total
end
