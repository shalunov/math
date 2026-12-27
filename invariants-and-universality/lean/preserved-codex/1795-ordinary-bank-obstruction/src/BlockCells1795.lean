import OrdinaryTableBank1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n S₀ F₀ A₀ Z₀ R₀ bank T t x₀ y₀ b a U₀ W W₀ E δ ν β h f F P₀ : S.{u}}
  {k : ℕ} {D₀ : DomainsOn V O Θ K}

def cell (n t w : S.{u}) := pairSet (pairSet n t) w

structure Cells (D₀ : DomainsOn V O Θ K) (I W : S.{u}) : Prop where
  inside : W ∈ V
  shape : ∀ z ∈ W, ∃ n ∈ I, ∃ t, pairSet n t ∈ D₀.faces ∧ ∃ w ∈ O, z.Equiv (cell n t w)
  read : ∀ n t w, cell n t w ∈ W ↔ n ∈ I ∧ pairSet n t ∈ D₀.faces ∧ w ∈ O

theorem cells (c : Frame V m) (ho : O ∈ V) (D₀ : DomainsOn V O Θ K)
    (hi : A₀ ∈ V) : ∃ W, Cells D₀ A₀ W := by
  let r (x _y : S.{u}) := ∃ n ∈ A₀, ∃ t ∈ D₀.tags, x.Equiv (pairSet n t)
  have d : Relation c r := fun x _ => (con c hi).some ((con c D₀.tagsIn).some
    (x.wk.wk.eq ((var c).wk.pair (var c))))
  obtain ⟨W,hw,p⟩ := d.collect D₀.facesIn ho
  refine ⟨W,hw,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,w,hy,u⟩ := p.1 _ hz
    obtain ⟨n,hn,t,_,e⟩ := (p.2 _ hx _ hy).mp ((PSet.Mem.congr_left u).mp hz)
    exact ⟨_,hn,_,(PSet.Mem.congr_left e).mp hx,_,hy,u.trans (pairSet_congr e (.refl _))⟩
  intro n t w
  unfold cell
  rw [memberPair p]
  constructor
  · rintro ⟨q,g,_,h,_,_,e⟩
    exact ⟨(PSet.Mem.congr_left (groundPair_inj e).1).mpr h,q,g⟩
  exact fun ⟨hn,u,z⟩ => ⟨u,z,n,hn,t,((memberPair D₀.faceRows).mp u).2.1,.refl _⟩

theorem Cells.fibre (r : Cells D₀ A₀ W) (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (hn : n ∈ O) (hi : n ∈ A₀)
    (sl : Slice V n Θ S₀ F₀) (t w : S.{u}) :
    cell n t w ∈ W ↔ t ∈ F₀ ∧ w ∈ O := by
  obtain ⟨s,f,u,_,v⟩ := slices c D₀ ho down hn
  rw [r.read,and_iff_right hi,← v,u.face,sl.face]

/-- One basis assignment on the entire disjoint union of blocks. -/
def Assignment (V W A : S.{u}) (g : Weight.Raw.{u}) := A ∈ V ∧ SetFunction W g.X A

theorem splitVectors {g : Weight.Raw.{u}} (c : Frame V m) (ho : O ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (hn : n ∈ O) (hi : n ∈ A₀)
    (r : Cells D₀ A₀ W) (sl : Slice V n Θ S₀ F₀) (hx : g.X ∈ V)
    (a : Assignment V W W₀ g) :
    ∃ P A, Images.Vectors V F₀ O g P A ∧ ∀ t ∈ F₀, ∀ w ∈ O, ∀ y,
      pairSet (pairSet t w) y ∈ A ↔ pairSet (cell n t w) y ∈ W₀ := by
  obtain ⟨P,hp,q⟩ := c.prod sl.faces ho
  let u (z v : S.{u}) := ∃ t ∈ F₀, ∃ w ∈ O, z.Equiv (pairSet t w) ∧ v.Equiv (cell n t w)
  have d : Relation c u := fun z v => (con c sl.faces).some ((con c ho).some
    ((z.wk.wk.eq ((var c).wk.pair (var c))).and
      (v.wk.wk.eq (((con c (c.down ho hn)).pair (var c).wk).pair (var c)))))
  have maps : MapsTo P W u := by
    intro z hz
    obtain ⟨t,ht,w,hw,e⟩ := (q z).mp hz
    refine ⟨⟨_,(r.fibre c ho down hn hi sl t w).mpr ⟨ht,hw⟩,_,ht,_,hw,e,.refl _⟩,?_⟩
    rintro _ _ _ _ ⟨_,_,_,_,l,v⟩ ⟨_,_,_,_,h,b⟩
    obtain ⟨p,s⟩ := groundPair_inj (l.symm.trans h)
    exact v.trans ((pairSet_congr (pairSet_congr (.refl _) p) s).trans b.symm)
  obtain ⟨B₀,hb,fn,edges⟩ := d.graph hp r.inside maps
  obtain ⟨A,ha,f,given⟩ := chain c hp r.inside hx hb fn a.1 a.2
  refine ⟨P,A,⟨hp,q,ha,f⟩,?_⟩
  intro t ht w hw y
  have inside := (r.fibre c ho down hn hi sl t w).mpr ⟨ht,hw⟩
  have z := (edges _ ((prodPair q).mpr ⟨ht,hw⟩) _ inside).mpr ⟨t,ht,w,hw,.refl _,.refl _⟩
  obtain ⟨b,_,u⟩ := (a.2.2 _ inside).1
  exact ⟨fun v => (PSet.Mem.congr_left (pairSet_congr (.refl _)
    (unique f (given _ _ _ z u) v))).mp u,given _ _ _ z⟩

end IU1795.Ordinary.Transport
end
