import OriginalCoding1794

/-! The ordinary full-name producer on the given ground, order and filter.
It applies in particular to a separative order read from C and R themselves. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

open IU1632

structure Producer (V C R g : Obj.{u}) (e : Presentation P B) (k : P → Obj.{u}) : Prop where
  context : Context V C R g e k
  collection : Collection V
  dense : DenseImages e
  old : V ⊆ byNames V C g
  transitive : Trans (byNames V C g)
  generic : g ∈ byNames V C g
  lift : ∀ a ∈ V, IsName C a → GroundTree e k V (tree e k a) ∧
    (pack e k (tree e k a)).Equiv a ∧ expansion e k (tree e k a) ∈ V ∧
    (interpret e k g (tree e k a)).Equiv (evalAt C g a)
  range_eq : ∀ z, z ∈ byNames V C g ↔
    ∃ n : Name B, expansion e k n ∈ V ∧ z.Equiv (interpret e k g n)
  atoms : ∀ m n : Name B, expansion e k m ∈ V → expansion e k n ∈ V →
    (selected e k g (beq m n) ↔ (interpret e k g m).Equiv (interpret e k g n)) ∧
    (selected e k g (mem m n) ↔ interpret e k g m ∈ interpret e k g n)
  ordered : ∀ m n : Name B, (interpret e k g (pair m n)).Equiv
    (pairSet (interpret e k g m) (interpret e k g n))
  cartesian : ∀ m n : Name B, Cartesian (interpret e k g m) (interpret e k g n)
    (interpret e k g (product m n))
  products : ∀ a ∈ byNames V C g, ∀ b ∈ byNames V C g, ∃ p ∈ byNames V C g, Cartesian a b p
  powers : ∀ a ∈ byNames V C g, ∃ p ∈ byNames V C g, FullSubsets (byNames V C g) a p
  functions : ∀ a ∈ byNames V C g, ∀ b ∈ byNames V C g,
    ∃ p ∈ byNames V C g, FullFunctions (byNames V C g) a b p
  partitions : ∀ a ∈ V, ∀ b ∈ V, ∀ (Y : Type (u+1)) (v : Y → Obj.{u}), Enumeration b v →
    Y → ∀ f ∈ byNames V C g, SetFunction a b f →
      ∃ t ∈ V, Decision a b g t f k ∧ ∀ x ∈ a, ∃ i : Index B Y,
        (∀ j, i.piece j = piece e k t x (v j)) ∧
        ∀ j, selected e k g (i.piece j) ↔ pairSet x (v j) ∈ f
  powerMap : ∀ a ∈ V, ∀ Q ∈ V, OrdinalDomain Q →
    ∀ O ∈ V, FullSubsets V a O → SetBijection V Q O →
    ∀ D ∈ V, Cartesian a C D → SetAtMost V D a →
      ∀ S ∈ byNames V C g, FullSubsets (byNames V C g) a S → SetBijection (byNames V C g) Q S

theorem Context.producer (l : Context V C R g e k) (c : Collection V) (d : DenseImages e) :
    Producer V C R g e k :=
  ⟨l,c,d,old_included l.d c l.c l.gen,trans_extension l.d.trans,l.generic_mem c,
    fun _ ha na => ⟨ground_tree l.o l.ref ha na,pack_tree l.o l.ref na,l.expanded c ha na,
      value_tree l.o l.ref l.gen na⟩,l.expanded_range c,
    fun _ _ hm hn => l.mixed_atoms d (.inr hm) (.inr hn),value_pair e k l.gen l.o,
    l.cartesian_value,fun _ ha _ hb => l.products ha hb,fun _ ha => l.powers ha,
    fun _ ha _ hb => l.functions ha hb,fun _ ha _ hb _ _ w j _ hf =>
      l.partitions d c ha hb w j hf,fun _ ha _ hq u _ ho o h _ hd p le _ hs =>
      l.power_bijection c ha hq u ho o h hd p le hs⟩

theorem hereditary_domain_17_9_4 [Separated C R] (d : Ground V) (c : Collection V)
    (hc : C ∈ V) (hr : R ∈ V) (h : SetGeneric V C R g) :
    Producer V C R g (regular (Point C R)) (@repr C R) :=
  (of_order d hc hr h).producer c denseRegular

def Original (e : Presentation P B) : Prop :=
  ∀ V g : Obj.{u}, Ground V → Collection V → keys P ∈ V → orderGraph P ∈ V →
    SetGeneric V (keys P) (orderGraph P) g →
    Producer V (keys P) (orderGraph P) g e Raw.label ∧
    (∀ z, z ∈ byNames V (keys P) g ↔
      ∃ n : Name B, encode e n ∈ V ∧ z.Equiv (interpret e Raw.label g n)) ∧
    ∀ a ∈ V, IsName (keys P) a → encode e (readName e a) ∈ V ∧
      (evalAt (keys P) g (encode e (readName e a))).Equiv (evalAt (keys P) g a)

theorem original (d : DenseImages e) (r : Reflects e) : Original e := by
  intro V g h c hc hr hg
  have l : Context V (keys P) (orderGraph P) g e Raw.label := ⟨h,hc,hr,raw_order,r,hg⟩
  exact ⟨l.producer c d,l.raw_range c,fun _ ha => l.raw_read c ha⟩

end IU1794.Extension.Internal.Ordinary.Total
end
