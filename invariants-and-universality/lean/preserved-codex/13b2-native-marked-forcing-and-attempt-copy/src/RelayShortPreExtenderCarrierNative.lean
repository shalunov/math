import RelaySeedIntrinsicTransitiveNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

/-- The exact finite-rank bounded stock in the predecessor, with
functions allowed any domain coded as a subset of the critical stock. -/
def PartialFunctionOn (V : ZFCModel.{0}) (κ A f D : V.obj) :=
  V.sub D κ ∧ LevyGraph V f D A

/-- A genuinely represented E on the predecessor's subsets of κ, and
a corresponding typed binary E on decoded ordered-pair tests. -/
def ShortRepresentative (V : ZFCModel.{0})
    (κ A F E₁ Λ p : V.obj) :=
  ∃ f a D B, V.mem f F ∧ V.mem a Λ ∧ PartialFunctionOn V κ A f D ∧
    V.atPair E₁ D B ∧ V.mem a B ∧ p = V.ordered f a

theorem actual_partial_function_stock {κ A : V.obj} :
    ∃ F, ∀ f, V.mem f F ↔ ∃ D, PartialFunctionOn V κ A f D := by
  obtain ⟨P,p⟩ := V.cartesian κ A
  obtain ⟨F,h⟩ := V.cut (V.power P) (push κ (V.env A))
    (fun s => ∃ D, PartialFunctionOn V (s 1) (s 2) (s 0) D)
    (by unfold PartialFunctionOn LevyGraph; sets16410)
  change ∀ f, V.mem f F ↔ V.mem f (V.power P) ∧
    ∃ D, PartialFunctionOn V κ A f D at h
  refine ⟨F,fun f => (h _).trans ⟨And.right,?_⟩⟩
  rintro ⟨D,d,l⟩
  refine ⟨(V.laws.power_spec _ _).mpr ?_,D,d,l⟩
  intro t ht
  obtain ⟨i,j,id,ja,rfl⟩ := l.1 _ ht
  exact (p _).mpr ⟨i,j,d _ id,ja,rfl⟩

theorem actual_short_representatives {κ A E₁ Λ : V.obj} :
    ∃ F P, (∀ f, V.mem f F ↔ ∃ D, PartialFunctionOn V κ A f D) ∧
      ∀ p, V.mem p P ↔ ShortRepresentative V κ A F E₁ Λ p := by
  obtain ⟨F,f⟩ := actual_partial_function_stock (κ := κ) (A := A)
  obtain ⟨Q,q⟩ := V.cartesian F Λ
  obtain ⟨P,p⟩ := V.cut Q (push κ (push A (push F (push E₁ (V.env Λ)))))
    (fun s => ShortRepresentative V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
    (by unfold ShortRepresentative PartialFunctionOn LevyGraph; sets16410)
  change ∀ x, V.mem x P ↔ V.mem x Q ∧ ShortRepresentative V κ A F E₁ Λ x at p
  refine ⟨F,P,f,fun x => (p _).trans ⟨And.right,?_⟩⟩
  rintro ⟨f,a,D,B,ff,aa,r,e,ab,x⟩
  exact ⟨(q _).mpr ⟨f,a,ff,aa,x⟩,f,a,D,B,ff,aa,r,e,ab,x⟩

def ShortBinaryTest (V : ZFCModel.{0}) (f g S : V.obj) (b : Bool) :=
  ∀ z, V.mem z S ↔ ∃ i k u v, V.atPair f i u ∧ V.atPair g k v ∧
    z = V.ordered i k ∧ testAt V b u v

theorem actual_short_binary_test {κ A P f g D C : V.obj}
    (prod : V.Product κ κ P)
    (ff : PartialFunctionOn V κ A f D) (gg : PartialFunctionOn V κ A g C) (b : Bool) :
    ∃ S, V.sub S P ∧ ShortBinaryTest V f g S b := by
  obtain ⟨S,s⟩ := V.cut P (push f (V.env g)) (fun q =>
    ∃ i k u v, V.atPair (q 1) i u ∧ V.atPair (q 2) k v ∧
      q 0 = V.ordered i k ∧ testAt V b u v)
    (by cases b <;> unfold testAt <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> sets16410)
  change ∀ z, V.mem z S ↔ V.mem z P ∧
    ∃ i k u v, V.atPair f i u ∧ V.atPair g k v ∧
      z = V.ordered i k ∧ testAt V b u v at s
  refine ⟨S,fun z zs => ((s _).mp zs).1,fun z => (s _).trans ⟨And.right,?_⟩⟩
  rintro ⟨i,k,u,v,iu,kv,rfl,test⟩
  have ix := ff.1 _ (pair_domain ff.2.map iu).1
  have kx := gg.1 _ (pair_domain gg.2.map kv).1
  exact ⟨(prod _).mpr ⟨i,k,ix,kx,rfl⟩,i,k,u,v,iu,kv,rfl,test⟩

def ShortExtenderRead (V : ZFCModel.{0}) (E₂ p q : V.obj) (b : Bool) :=
  ∃ f g a c S B, p = V.ordered f a ∧ q = V.ordered g c ∧
    ShortBinaryTest V f g S b ∧ V.atPair E₂ S B ∧ V.mem (V.ordered a c) B

/-- The actual E-image test relation on predecessor functions and
issuing-stage support labels. Equality and membership graphs use
exact product tests, independently of any target embedding. -/
theorem actual_short_test_graph {E₂ P : V.obj} (b : Bool) :
    ∃ R, V.Rel P P R (fun p q => ShortExtenderRead V E₂ p q b) := by
  obtain ⟨R,r⟩ := V.relate P P (V.env E₂)
    (fun s => ShortExtenderRead V (s 2) (s 0) (s 1) b)
    (by cases b <;> unfold ShortExtenderRead ShortBinaryTest testAt <;>
        simp only [Bool.false_eq_true,ite_false,ite_true] <;> sets16410)
  exact ⟨R,r⟩

end IU13B2.Dyadic.InternalTree.Loom
