import Word1795

/-! All outputs, all decoders and the list itself are sets of the
same V. Their graph equations hold at every internal argument. -/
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
namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)
  {L : List S.{u}} {host arg key seq token argSlot time value : S.{u}}

variable {J args rules f W : S.{u}}

def output (L : List S.{u}) (host arg y : S.{u}) :=
  ∀ k ∈ O, k ∈ y ↔ H.read C L host arg k

theorem outputD (hL : ∀ i ∈ L, i ∈ V) (hh : T c R h) (ht : T c R t) (hy : T c R y) :
    D c R (fun z => H.output C L (h z) (t z) (y z)) :=
  (con c C.omega).all (((var c).mem hy.wk).bi (H.readD C hL hh.wk ht.wk (var c)))

theorem makeOutput (c : Frame V m) (hL : ∀ i ∈ L, i ∈ V)
    (hh : host ∈ V) (ht : arg ∈ V) :
    ∃ y ∈ Rl, H.output C L host arg y := by
  obtain ⟨y,hy,g⟩ := separate c C.omega (H.read C L host arg)
    (H.readD C hL (con c hh) (con c ht) (var c))
  exact ⟨y,(C.full _ hy).mpr (PSet.subset_iff.mpr fun _ h => ((g _).mp h).1),
    fun _ hk => (g _).trans (and_iff_right hk)⟩

theorem outputEq (c : Frame V m) {u v : S.{u}} (hu : u ∈ Rl) (hv : v ∈ Rl)
    (pu : H.output C L host arg u) (pv : H.output C L host arg v) : u.Equiv v := by
  apply PSet.Mem.ext
  intro k
  have sub (x) (hx : x ∈ Rl) : k ∈ x → k ∈ O :=
    fun h => PSet.subset_iff.mp ((C.full _ (c.down C.reals hx)).mp hx) h
  exact ⟨fun h => (pv k (sub _ hu h)).mpr ((pu k (sub _ hu h)).mp h),
    fun h => (pu k (sub _ hv h)).mpr ((pv k (sub _ hv h)).mp h)⟩

theorem incompatible (c : Frame V m) {u : S.{u}} (hu : u ∈ Rl)
    (pu : H.output C L host arg u) (bad : ¬H.compatible C L host arg) :
    ∀ z, z ∉ u := by
  intro z hz
  have ho := PSet.subset_iff.mp ((C.full _ (c.down C.reals hu)).mp hu) hz
  exact H.zeroBit C bad ((pu _ ho).mp hz)

def rule (L : List S.{u}) (args host f : S.{u}) :=
  ∀ t ∈ args, ∀ y ∈ Rl, pairSet t y ∈ f ↔ H.output C L host t y

theorem ruleD (c : Frame V m) (hL : ∀ i ∈ L, i ∈ V) (ha : args ∈ V) :
    Relation c (H.rule C L args) := by
  intro A R x y hx hy
  exact (con c ha).graphSpec (con c C.reals) hy
    (p' := fun w => H.output C L (x w)) (H.outputD C hL hx.wk.wk (var c).wk (var c))

theorem decoder (c : Frame V m) (hL : ∀ i ∈ L, i ∈ V) (ha : args ∈ V)
    (space : FullFunctions V args Rl rules) (hh : host ∈ V) :
    ∃ f ∈ rules, Graph args Rl f (H.output C L host) := by
  have rel : Relation c (H.output C L host) := fun x y => H.outputD C hL (con c hh) x y
  obtain ⟨f,hf,g⟩ := rel.graph ha C.reals (fun _ ht =>
    ⟨H.makeOutput C c hL hh (c.down ha ht),fun _ u _ v => H.outputEq C c u v⟩)
  exact ⟨f,(space _ hf).mpr g.1,g⟩

structure Bank (L : List S.{u}) (J args rules W : S.{u}) : Prop where
  inside : W ∈ V
  function : SetFunction J rules W
  apply : ∀ h ∈ J, ∀ f ∈ rules, pairSet h f ∈ W ↔ H.rule C L args h f
  decoder : ∀ h ∈ J, ∀ f ∈ rules, pairSet h f ∈ W → Graph args Rl f (H.output C L h)
  zero : ∀ h ∈ J, ∀ f ∈ rules, pairSet h f ∈ W →
    ∀ t ∈ args, ∀ y ∈ Rl, pairSet t y ∈ f → ¬H.compatible C L h t → ∀ z, z ∉ y

theorem makeBank (c : Frame V m) (hL : ∀ i ∈ L, i ∈ V) (hj : J ∈ V)
    (ha : args ∈ V) (hr : rules ∈ V) (space : FullFunctions V args Rl rules) :
    ∃ W, H.Bank C L J args rules W := by
  have fn (f) (hf : f ∈ rules) := (space _ (c.down hr hf)).mp hf
  have maps : MapsTo J rules (H.rule C L args) := by
    intro host hh
    obtain ⟨f,hf,_,e⟩ := H.decoder C c hL ha space (c.down hj hh)
    exact ⟨⟨_,hf,e⟩,fun _ a _ b u v => graphEq (r := H.output C L host)
      ⟨fn _ a,u⟩ ⟨fn _ b,v⟩⟩
  obtain ⟨W,hW,hf,h⟩ := Relation.graph (H.ruleD C c hL ha) hj hr maps
  refine ⟨W,hW,hf,h,fun _ u _ v e => ⟨fn _ v,(h _ u _ v).mp e⟩,?_⟩
  exact fun _ u _ v e _ ht _ hy a =>
    H.incompatible C c hy ((((h _ u _ v).mp e) _ ht _ hy).mp a)

end Hosts

end IU1795.Ordinary
end
