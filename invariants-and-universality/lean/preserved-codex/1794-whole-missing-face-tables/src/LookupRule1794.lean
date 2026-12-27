import FaceArgument1794

/-! An actual real-valued rule obtained by bounded separation, using a fixed default outside the image of the site map. -/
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

variable {A L : Obj.{u}}

def Lookup (X H A b t y : Obj.{u}) :=
  (∃ x ∈ X, pairSet t x ∈ H ∧ pairSet x y ∈ A) ∨
  ((∀ x ∈ X, ¬pairSet t x ∈ H) ∧ y.Equiv b)

theorem Bound.lookupTest (l : Bound V C R g e k T S) :
    Test V C g T k (fun v => ∃ u ∈ v 0, ∃ t ∈ u, ∃ y ∈ u, (v 0).Equiv (pairSet t y) ∧
      Lookup (v 1) (v 2) (v 3) (v 4) t y) :=
  l.someTest 0 5 (l.someTest 5 6 (l.someTest 5 7 (l.andTest (l.pairTest 0 6 7)
    (l.orTest (l.someTest 1 8 (l.andTest (l.edgeTest 2 6 8) (l.edgeTest 3 8 7)))
      (l.andTest (l.allTest 1 8 (l.notTest (l.edgeTest 2 6 8))) (l.eqTest 7 4))))))

theorem Context.lookup_rule (l : Context V C R g e k)
    (ht : T ∈ byNames V C g) (hs : S ∈ byNames V C g) (hx : x ∈ byNames V C g)
    (hh : H ∈ byNames V C g) (ha : A ∈ byNames V C g) (hb : b ∈ S)
    (one : SingleOn T x H) (fn : SetFunction x S A) :
    ∃ D ∈ byNames V C g, SetFunction T S D ∧ ∀ t ∈ T, ∀ z ∈ x, pairSet t z ∈ H →
      ∀ y ∈ S, pairSet z y ∈ A → pairSet t y ∈ D := by
  obtain ⟨_,hp,pr⟩ := l.products ht hs
  obtain ⟨D,hd,r⟩ := l.select hp hx hh ha (trans_extension l.d.trans hs hb) _
    (fun L => L.lookupTest)
  have eq (t) (h : t ∈ T) (y) (u : y ∈ S) : pairSet t y ∈ D ↔ Lookup x H A b t y := by
    constructor
    · intro e'
      obtain ⟨_,_,v,_,w,_,a,m⟩ := ((r _).mp e').2
      obtain ⟨ev,ew⟩ := groundPair_inj a
      change Lookup x H A b v w at m
      rcases m with ⟨_,hz,h₁,h₂⟩|⟨f,t⟩
      · exact .inl ⟨_,hz,(PSet.Mem.congr_left (pairSet_congr ev (.refl _))).mpr h₁,
          (PSet.Mem.congr_left (pairSet_congr (.refl _) ew)).mpr h₂⟩
      · exact .inr ⟨fun _ hz e => f _ hz
          ((PSet.Mem.congr_left (pairSet_congr ev (.refl _))).mp e),ew.trans t⟩
    · obtain ⟨_,hu,a,c⟩ := both t y
      exact fun m => (r _).mpr ⟨(pr _).mpr ⟨_,h,_,u,.refl _⟩,_,hu,_,a,_,c,.refl _,m⟩
  refine ⟨_,hd,⟨fun _ h => (pr _).mp ((r _).mp h).1,fun t h => ⟨?_,?_⟩⟩,
    fun _ u _ hz a _ hy v => (eq _ u _ hy).mpr (.inl ⟨_,hz,a,v⟩)⟩
  · by_cases g : ∃ z ∈ x, pairSet t z ∈ H
    · obtain ⟨_,hz,m⟩ := g
      obtain ⟨_,hy,v⟩ := (fn.2 _ hz).1
      exact ⟨_,hy,(eq _ h _ hy).mpr (.inl ⟨_,hz,m,v⟩)⟩
    · exact ⟨_,hb,(eq _ h _ hb).mpr (.inr ⟨fun _ hz m => g ⟨_,hz,m⟩,.refl _⟩)⟩
  · intro y hy z hz e f
    rcases (eq _ h _ hy).mp e with ⟨_,hu,a,b⟩|⟨a,b⟩ <;>
      rcases (eq _ h _ hz).mp f with ⟨_,hv,c,d⟩|⟨c,d⟩
    · have ev := one _ h _ hu _ hv a c
      exact (fn.2 _ hv).2 _ hy _ hz ((PSet.Mem.congr_left (pairSet_congr ev (.refl _))).mp b) d
    · exact (c _ hu a).elim
    · exact (a _ hv c).elim
    · exact b.trans d.symm

end IU1794.Extension.Internal.Ordinary.Total
end
