import StampColors1794

/-! Compose an old color table with the actual internal identification of colors and reals. The resulting table is a hereditary value. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {A : Obj.{u}}

theorem Context.compose_graph (l : Context V C R g e k)
    (ha : a ∈ byNames V C g) (hk : K ∈ byNames V C g) (hs : S ∈ byNames V C g)
    (hf : F ∈ byNames V C g) (f : SetFunction a K F)
    (hh : H ∈ byNames V C g) (h : SetFunction K S H) :
    ∃ A ∈ byNames V C g, SetFunction a S A ∧
      ∀ x ∈ a, ∀ y ∈ K, pairSet x y ∈ F → ∃ b ∈ S, pairSet x b ∈ A ∧ pairSet y b ∈ H := by
  obtain ⟨_,ht,m⟩ := l.products ha hs
  obtain ⟨A,hA,r⟩ := l.select ht hk hf hh hs _ (fun L => L.compTest)
  have eq (x) (hx : x ∈ a) (y) (hy : y ∈ S) :
      pairSet x y ∈ A ↔ ∃ z ∈ K, pairSet x z ∈ F ∧ pairSet z y ∈ H := by
    rw [r]
    exact (and_iff_right ((m _).mpr ⟨_,hx,_,hy,.refl _⟩)).trans composite_pair
  have edge (x) (hx : x ∈ a) (y) (hy : y ∈ K) (u : pairSet x y ∈ F) :
      ∃ b ∈ S, pairSet x b ∈ A ∧ pairSet y b ∈ H := by
    obtain ⟨_,hb,t⟩ := (h.2 _ hy).1
    exact ⟨_,hb,(eq _ hx _ hb).mpr ⟨_,hy,u,t⟩,t⟩
  refine ⟨_,hA,⟨fun _ h => (m _).mp ((r _).mp h).1,fun x hx => ⟨?_,?_⟩⟩,edge⟩
  · obtain ⟨_,hy,u⟩ := (f.2 _ hx).1
    obtain ⟨_,hb,t,_⟩ := edge _ hx _ hy u
    exact ⟨_,hb,t⟩
  · intro y hy z hz a b
    obtain ⟨_,hi,c,d⟩ := (eq _ hx _ hy).mp a
    obtain ⟨_,hj,c',d'⟩ := (eq _ hx _ hz).mp b
    exact (h.2 _ hj).2 _ hy _ hz ((PSet.Mem.congr_left
      (pairSet_congr ((f.2 _ hx).2 _ hi _ hj c c') (.refl _))).mp d) d'

open IU1632
variable {I : Type (u+1)} [Nontrivial I] {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {G U L : Obj.{u}}

def BranchTable (X : I → Type (u+1)) (s₀ : Spaces.{u}) (K M G Z U W b H A : Obj.{u}) :=
  ∀ x : Tuple X, ∃ y ∈ K, Colored K M G Z U W b (Raw.label (coord X x)) y ∧
    ∃ r ∈ s₀.reals, pairSet (Raw.label (coord X x)) r ∈ A ∧ pairSet y r ∈ H

theorem Producer.new_table (p : Producer V C R g e k)
    (s : SingularData V K M) (c : ColorBook V K M G Z U)
    (dom : FaceDomain (byNames V C g) omegaCode K X s₀)
    (hx : keys (sites X) ∈ V) (hw : W ∈ V) (w : SetFunction (keys (sites X)) M W)
    (hb : b ∈ V) (hh : H ∈ byNames V C g) (code : SetFunction K s₀.reals H) :
    ∃ A ∈ s₀.outputs, BranchTable X s₀ K M G Z U W b H A := by
  have old := PSet.subset_iff.mp p.old
  obtain ⟨_,hf,f,m⟩ := c.table p.context.d s hx hw w hb
  obtain ⟨_,ha,t,r⟩ := p.context.compose_graph (old hx) (old s.ground) dom.reals
    (old hf) f hh code
  refine ⟨_,(dom.tableSet _ ha).mpr t,fun x => ?_⟩
  have h := (keys_enum _).inside (coord X x)
  obtain ⟨_,hy,a⟩ := (f.2 _ h).1
  exact ⟨_,hy,(m _ h _ hy).mp a,r _ h _ hy a⟩

end IU1794.Extension.Internal.Ordinary.Total
end
