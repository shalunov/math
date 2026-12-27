import PositionChart1795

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

variable {n P ord old arg : S.{u}} {keys : List S.{u}}

def Reindexed (n P K ord old arg : S.{u}) :=
  ∀ i ∈ n, ∀ l ∈ P, pairSet i l ∈ ord → ∀ b ∈ K, pairSet l b ∈ old ↔ pairSet i b ∈ arg

theorem reindexedD {a b d : A → S.{u}} (tn : T c R x) (tp : T c R y) (tk : T c R z)
    (to' : T c R a) (tu : T c R b) (tv : T c R d) :
    D c R (fun w => Reindexed (x w) (y w) (z w) (a w) (b w) (d w)) :=
  tn.all (tp.wk.all ((to'.wk.wk.edge (var c).wk (var c)).imp
    (tk.wk.wk.all ((tu.wk.wk.wk.edge (var c).wk (var c)).bi
      (tv.wk.wk.wk.edge (var c).wk.wk (var c))))))

theorem toCanonical (c : Frame V m) (hn : n ∈ V) (hp : P ∈ V) (hk : K ∈ V)
    (q : Positions V N n P ord keys) (ht : old ∈ V) (fn : SetFunction P K old) :
    ∃ arg ∈ V, SetFunction n K arg ∧ Reindexed n P K ord old arg := by
  obtain ⟨g,hg,f,e⟩ := Weight.compose c hn hp hk q.enum ht fn
  refine ⟨g,hg,f,fun i hi l hl h b hb => ?_⟩
  rw [e _ hi _ hb]
  refine ⟨fun u => ⟨_,hl,h,u⟩,?_⟩
  rintro ⟨_,_,v,w⟩
  exact (PSet.Mem.congr_left (pairSet_congr (unique q.order.1.1 h v) (.refl _))).mpr w

def back (n ord arg l b : S.{u}) := ∃ i ∈ n, pairSet i l ∈ ord ∧ pairSet i b ∈ arg

theorem backGraph (q : OrderGraph n P ord) (fn : SetFunction P K old)
    (h : Reindexed n P K ord old arg) : Graph P K old (back n ord arg) := by
  refine ⟨fn,fun l hl b hb => ⟨fun u => ?_,?_⟩⟩
  · obtain ⟨i,hi,g⟩ := q.2 l hl
    exact ⟨i,hi,g,(h i hi l hl g b hb).mp u⟩
  rintro ⟨_,hi,g,u⟩
  exact (h _ hi l hl g b hb).mpr u

theorem fromCanonical (c : Frame V m) (hn : n ∈ V) (hp : P ∈ V) (hk : K ∈ V)
    (q : Positions V N n P ord keys) (hg : arg ∈ V) (fn : SetFunction n K arg) :
    ∃ old ∈ V, SetFunction P K old ∧ Reindexed n P K ord old arg := by
  have d : Relation c (back n ord arg) := fun l b => (con c hn).some
    (((con c q.inside).edge (var c) l.wk).and ((con c hg).edge (var c) b.wk))
  have maps : MapsTo P K (back n ord arg) := by
    intro l hl
    obtain ⟨i,hi,h⟩ := q.order.2 l hl
    obtain ⟨b,hb,u⟩ := (fn.2 i hi).1
    refine ⟨⟨_,hb,_,hi,h,u⟩,?_⟩
    rintro _ _ _ _ ⟨_,ha,v,a⟩ ⟨_,hc,w,b⟩
    have e := q.order.1.2 l hl _ ha _ hc v w
    exact unique fn ((PSet.Mem.congr_left (pairSet_congr e (.refl _))).mp a) b
  obtain ⟨f,hf,g,e⟩ := d.graph hp hk maps
  refine ⟨_,hf,g,fun i hi l hl h b hb => ?_⟩
  rw [e _ hl _ hb]
  refine ⟨?_,fun u => ⟨_,hi,h,u⟩⟩
  rintro ⟨_,hx,v,w⟩
  exact (PSet.Mem.congr_left (pairSet_congr (q.order.1.2 l hl _ hi _ hx h v) (.refl _))).mpr w

theorem application {i l b : S.{u}} (q : OrderGraph n P ord) (u : SetFunction P K old)
    (v : SetFunction n K arg) (h : Reindexed n P K ord old arg) (g : pairSet i l ∈ ord) :
    pairSet l b ∈ old ↔ pairSet i b ∈ arg :=
  let s := typed q.1.1 g
  ⟨fun p => (h _ s.1 _ s.2 g _ (typed u p).2).mp p,
    fun p => (h _ s.1 _ s.2 g _ (typed v p).2).mpr p⟩

end IU1795.Ordinary.Canonical
end
