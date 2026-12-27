import ConditionSize1794

/-! The bounded level formula contains every condition at some finite stage. Each individual level has the asserted finite width. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1637Cohen
variable {κ : Cardinal.{u+1}} {O : Obj.{u}} {k : Add κ → Obj.{u}}
  {v : Carrier κ → Obj.{u}} {w : Carrier ℵ₀ × Bool → Obj.{u}}
variable {A N n : Obj.{u}}

theorem CohenBits.on_level (c : CohenBits V K omegaCode H k v w) (d : Ground V)
    (hk : K ∈ V) (ho : omegaCode ∈ V) (u : LevelPool V omegaCode K T A N) (p : Add κ) :
    ∃ n ∈ omegaCode, Level K omegaCode H T N n (k p) := by
  let := (add_finite p).fintype
  obtain ⟨n,hn,f,t⟩ := level_of_finite p.graph
  have inc (a : p.graph) : entryCode v w a.val ∈ T :=
    (u.prod _).mpr ⟨_,c.columns.inside _,_,c.colors.inside _,.refl _⟩
  obtain ⟨F,hf,r⟩ := d.finite_graph hk p.graph
    (fun a => pairSet (f a) (entryCode v w a.val))
    (fun a => d.ordered (d.trans (d.trans ho hn) (t.inside a)) (d.trans u.entries (inc a)))
  have sub : F ⊆ A := by
    apply PSet.subset_iff.mpr
    intro z hz
    obtain ⟨a,e⟩ := (r _).mp hz
    exact (u.pair _).mpr ⟨_,(ordinal_domain _).trans hn (t.inside a),_,inc a,e⟩
  refine ⟨_,hn,_,(u.power _ hf).mpr sub,?_,?_⟩
  · intro x _ y _ z _ e e'
    obtain ⟨a,h⟩ := (r _).mp e
    obtain ⟨b,h'⟩ := (r _).mp e'
    obtain ⟨i,j⟩ := groundPair_inj h
    obtain ⟨i',j'⟩ := groundPair_inj h'
    have : a = b := t.inj _ _ (i.symm.trans i')
    subst b
    exact j.trans j'.symm
  · intro z _ h
    obtain ⟨a,e⟩ := (c.cells _ _).mp h
    exact ⟨_,t.inside a,(r _).mpr ⟨a,pairSet_congr (.refl _) e⟩⟩

theorem CohenBits.level_size (c : CohenBits V K O H k v w)
    (u : LevelPool V O K T A N) {I : Type (u+1)} [Fintype I] {f : I → Obj.{u}}
    (t : Enumeration n f) (p : Add κ) (h : Level K O H T N n (k p)) :
    (add_finite p).toFinset.card ≤ Fintype.card I := by
  classical
  obtain ⟨F,_,m,r⟩ := h
  have inc (a : p.graph) : entryCode v w a.val ∈ T :=
    (u.prod _).mpr ⟨_,c.columns.inside _,_,c.colors.inside _,.refl _⟩
  have f' (a : p.graph) : ∃ i, pairSet (f i) (entryCode v w a.val) ∈ F := by
    obtain ⟨_,hj,e⟩ := r _ (inc a) ((c.cells _ _).mpr ⟨a,.refl _⟩)
    obtain ⟨i,ei⟩ := (t.all _).mp hj
    exact ⟨_,(PSet.Mem.congr_left (pairSet_congr ei (.refl _))).mp e⟩
  choose g eg using f'
  let := (add_finite p).fintype
  have inj : Function.Injective g := by
    intro a b e
    exact Subtype.ext (c.entry_inj (m _ (t.inside (g b)) _ (inc a) _ (inc b)
      (by rw [← e];exact eg a) (eg b)))
  have le := Fintype.card_le_of_injective g inj
  have eq : (add_finite p).toFinset.card = Fintype.card p.graph := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun a => ⟨_, (add_finite p).mem_toFinset.mp a.property⟩,
      fun a => ⟨_,(add_finite p).mem_toFinset.mpr a.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact eq.le.trans le

end IU1794.Extension.Internal.Ordinary.Total
end
