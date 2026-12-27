import Separation1795

/-! Graph comprehension and direct application with Kuratowski pairs. -/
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

variable {a b f : S.{u}} {r : S.{u} → S.{u} → Prop}

def Relation (c : Frame V m) (r : S.{u} → S.{u} → Prop) :=
  ∀ {A : Type (u+2)} {R : Env B → A → Prop} {x y : A → S.{u}},
    T c R x → T c R y → D c R (fun w => r (x w) (y w))

theorem Relation.congr (h : Relation c r) {i j i' j' : S.{u}} (hi : i ∈ V) (hj : j ∈ V)
    (ei : i.Equiv i') (ej : j.Equiv j') : r i j ↔ r i' j' := by
  obtain ⟨x,ex⟩ := c.name hi
  obtain ⟨y,ey⟩ := c.name hj
  let R := bind m (bind m (init B))
  obtain ⟨f,_,d⟩ := h (R := R) (var c).wk (var c)
  have hl := c.ops.cons _ ey.choose _ (c.ops.cons _ ex.choose _ c.ops.nil)
  exact (d _ hl (j,i,⟨()⟩) ⟨y,[x],rfl,c.ops.cons _ ex.choose _ c.ops.nil,ey,
    x,[],rfl,c.ops.nil,ex,trivial⟩).symm.trans (d _ hl (j',i',⟨()⟩)
    ⟨y,[x],rfl,c.ops.cons _ ex.choose _ c.ops.nil,⟨ey.choose,ej.symm.trans ey.choose_spec⟩,
      x,[],rfl,c.ops.nil,⟨ex.choose,ei.symm.trans ex.choose_spec⟩,trivial⟩)

theorem Frame.prod (c : Frame V m) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ s ∈ V, ∀ t, t ∈ s ↔ ∃ i ∈ a, ∃ j ∈ b, t.Equiv (pairSet i j) := by
  obtain ⟨x,hx,ex⟩ := c.name ha
  obtain ⟨y,hy,ey⟩ := c.name hb
  have w := m.model.founded
  refine ⟨_,c.inside (Full.ref m (m.laws.prod _ hx _ hy).1),fun t => ?_⟩
  simp only [PSet.Mem.congr_right ex,PSet.Mem.congr_right ey]
  rw [collapse_mem]
  constructor
  · rintro ⟨z,hz,ez⟩
    obtain ⟨i,j,hi,hj,rfl⟩ := (m.laws.productOf hx hy z).mp hz
    exact ⟨_,(collapse_mem w _ _).mpr ⟨i,hi,.refl _⟩,_,(collapse_mem w _ _).mpr ⟨j,hj,.refl _⟩,
      ez.trans (collapse_pair w m.kur i j)⟩
  · rintro ⟨i,hi,j,hj,e⟩
    obtain ⟨u,hu,eu⟩ := (collapse_mem w _ _).mp hi
    obtain ⟨v,hv,ev⟩ := (collapse_mem w _ _).mp hj
    exact ⟨_,(m.laws.productOf hx hy _).mpr ⟨u,v,hu,hv,rfl⟩,
      (e.trans (pairSet_congr eu ev)).trans (collapse_pair w m.kur u v).symm⟩

theorem Frame.space (c : Frame V m) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ s ∈ V, FullFunctions V a b s := by
  obtain ⟨x,hx,ex⟩ := c.name ha
  obtain ⟨y,hy,ey⟩ := c.name hb
  obtain ⟨s,hs,h⟩ := (m.full_sets (value G x hx) (value G y hy)).2
  exact ⟨s,(PSet.Mem.congr_right c.same).mpr hs,by
    simpa only [FullFunctions,SetFunction,PSet.Mem.congr_right ex,
      PSet.Mem.congr_right ey,PSet.Mem.congr_right c.same]⟩

theorem Frame.pair (c : Frame V m) (ha : a ∈ V) (hb : b ∈ V) : pairSet a b ∈ V := by
  obtain ⟨_,hx⟩ := c.name ha
  obtain ⟨_,hy⟩ := c.name hb
  exact c.inside (pairRef hx hy)

def Graph (a b f : S.{u}) (r : S.{u} → S.{u} → Prop) :=
  SetFunction a b f ∧ ∀ i ∈ a, ∀ j ∈ b, pairSet i j ∈ f ↔ r i j

def MapsTo (a b : S.{u}) (r : S.{u} → S.{u} → Prop) :=
  ∀ i ∈ a, (∃ j ∈ b, r i j) ∧ ∀ j ∈ b, ∀ k ∈ b, r i j → r i k → j.Equiv k

theorem Relation.graph (h : Relation c r) (ha : a ∈ V) (hb : b ∈ V) (hr : MapsTo a b r) :
    ∃ f ∈ V, Graph a b f r := by
  obtain ⟨s,hs,sp⟩ := c.prod ha hb
  obtain ⟨f,hf,fp⟩ := separate c hs (fun t => ∃ i ∈ a, ∃ j ∈ b,
    t.Equiv (pairSet i j) ∧ r i j) ((con c ha).some ((con c hb).some
      (((var c).wk.wk.eq ((var c).wk.pair (var c))).and (h (var c).wk (var c)))))
  have e (i) (hi : i ∈ a) (j) (hj : j ∈ b) : pairSet i j ∈ f ↔ r i j := by
    rw [fp,sp]
    constructor
    · rintro ⟨_,u,_,v,_,eq,h'⟩
      obtain ⟨eu,ev⟩ := groundPair_inj eq
      exact (h.congr (c.down ha hi) (c.down hb hj) eu ev).mpr h'
    exact fun h' => ⟨⟨i,hi,j,hj,.refl _⟩,i,hi,j,hj,.refl _,h'⟩
  refine ⟨f,hf,⟨fun z hz => (sp z).mp ((fp z).mp hz).1,fun i hi => ?_⟩,e⟩
  obtain ⟨⟨j,hj,fj⟩,uniq⟩ := hr i hi
  exact ⟨⟨j,hj,(e i hi j hj).mpr fj⟩,fun y hy z hz u v =>
    uniq _ hy _ hz ((e _ hi _ hy).mp u) ((e _ hi _ hz).mp v)⟩

theorem graphEq {g : S.{u}} (hf : Graph a b f r) (hg : Graph a b g r) : f.Equiv g := by
  apply PSet.Mem.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,j,hj,e⟩ := hf.1.1 z hz
    rw [PSet.Mem.congr_left e,hg.2 _ hi _ hj,← hf.2 _ hi _ hj]
    exact (PSet.Mem.congr_left e).mp hz
  · intro hz
    obtain ⟨i,hi,j,hj,e⟩ := hg.1.1 z hz
    rw [PSet.Mem.congr_left e,hf.2 _ hi _ hj,← hg.2 _ hi _ hj]
    exact (PSet.Mem.congr_left e).mp hz

theorem T.graphSpec {a' b' f' : A → S.{u}} (ha : T c R a') (hb : T c R b')
    (hf : T c R f') {p' : A → S.{u} → S.{u} → Prop}
    (h : D c (bind m (bind m R)) (fun w => p' w.2.2 w.2.1 w.1)) :
    D c R (fun w => ∀ i ∈ a' w, ∀ j ∈ b' w, pairSet i j ∈ f' w ↔ p' w i j) :=
  ha.all (hb.wk.all ((hf.wk.wk.edge (var c).wk (var c)).bi h))

end IU1795.Ordinary
end
