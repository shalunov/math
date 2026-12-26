import IU892MAD

/-! Internal sigma algebras, Borel subsets of Cantor space and its square, and category on the same cylinders. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def DiffSet (b x a : M) : Prop := ∀ t, t ∈ₘ b ↔ (t ∈ₘ x ∧ ¬ t ∈ₘ a)

theorem D.DiffSet (b x a : α) :
    D fun v : α → M => DiffSet (v b) (v x) (v a) := by
  unfold IU.SmallTests.DiffSet
  apply D.all
  apply D.iff
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.neg
  apply D.atom

def JoinSet (b x a : M) : Prop := ∀ t, t ∈ₘ b ↔ (t ∈ₘ x ∨ t ∈ₘ a)

theorem D.JoinSet (b x a : α) :
    D fun v : α → M => JoinSet (v b) (v x) (v a) := by
  unfold IU.SmallTests.JoinSet
  apply D.all
  apply D.iff
  apply D.atom
  apply D.disj
  apply D.atom
  apply D.atom

def DisjointIn (a b : M) : Prop := ∀ t, t ∈ₘ a → ¬ t ∈ₘ b

theorem D.DisjointIn (a b : α) :
    D fun v : α → M => DisjointIn (v a) (v b) := by
  unfold IU.SmallTests.DisjointIn
  apply D.all
  apply D.imp
  apply D.atom
  apply D.neg
  apply D.atom

def SeqUnion (b f w : M) : Prop := ∀ t, t ∈ₘ b ↔ (∃ n a, n ∈ₘ w ∧ Get f n a ∧ t ∈ₘ a)

theorem D.SeqUnion (b f w : α) :
    D fun v : α → M => SeqUnion (v b) (v f) (v w) := by
  unfold IU.SmallTests.SeqUnion
  apply D.all
  apply D.iff
  apply D.atom
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.Get
  apply D.atom

def SigmaIn (s x w : M) : Prop := (∀ a, a ∈ₘ s → Sub a x) ∧ x ∈ₘ s ∧
    (∀ a b, a ∈ₘ s → DiffSet b x a → b ∈ₘ s) ∧
    (∀ a b d, a ∈ₘ s → b ∈ₘ s → JoinSet d a b → d ∈ₘ s) ∧
    (∀ f b, MapTo f w s → SeqUnion b f w → b ∈ₘ s)

theorem D.SigmaIn (s x w : α) :
    D fun v : α → M => SigmaIn (v s) (v x) (v w) := by
  unfold IU.SmallTests.SigmaIn
  apply D.conj
  apply D.all
  apply D.imp
  apply D.atom
  apply D.sub
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.DiffSet
  apply D.atom
  apply D.conj
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.JoinSet
  apply D.atom
  apply D.all
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.imp
  apply D.SeqUnion
  apply D.atom

def Cylinder (a t c : M) : Prop := ∀ x, x ∈ₘ a ↔ (x ∈ₘ c ∧ Sub t x)

theorem D.Cylinder (a t c : α) :
    D fun v : α → M => Cylinder (v a) (v t) (v c) := by
  unfold IU.SmallTests.Cylinder
  apply D.all
  apply D.iff
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.sub

def BaseSigma (s c w : M) : Prop := SigmaIn s c w ∧
    ∀ a t, Word t w → Cylinder a t c → a ∈ₘ s

theorem D.BaseSigma (s c w : α) :
    D fun v : α → M => BaseSigma (v s) (v c) (v w) := by
  unfold IU.SmallTests.BaseSigma
  apply D.conj
  apply D.SigmaIn
  apply D.all
  apply D.all
  apply D.imp
  apply D.Word
  apply D.imp
  apply D.Cylinder
  apply D.atom

def BorelSet (a c w : M) : Prop := Sub a c ∧ ∀ s, BaseSigma s c w → a ∈ₘ s

theorem D.BorelSet (a c w : α) :
    D fun v : α → M => BorelSet (v a) (v c) (v w) := by
  unfold IU.SmallTests.BorelSet
  apply D.conj
  apply D.sub
  apply D.all
  apply D.imp
  apply D.BaseSigma
  apply D.atom

def Borels (s c w : M) : Prop := ∀ a, a ∈ₘ s ↔ BorelSet a c w

theorem D.Borels (s c w : α) :
    D fun v : α → M => Borels (v s) (v c) (v w) := by
  unfold IU.SmallTests.Borels
  apply D.all
  apply D.iff
  apply D.atom
  apply D.BorelSet

def SquareSigma (s h c w : M) : Prop := SigmaIn s h w ∧
    ∀ a b d t r, Word t w → Word r w → Cylinder a t c → Cylinder b r c →
      ProductOf d a b → d ∈ₘ s

theorem D.SquareSigma (s h c w : α) :
    D fun v : α → M => SquareSigma (v s) (v h) (v c) (v w) := by
  unfold IU.SmallTests.SquareSigma
  apply D.conj
  apply D.SigmaIn
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.Word
  apply D.imp
  apply D.Word
  apply D.imp
  apply D.Cylinder
  apply D.imp
  apply D.Cylinder
  apply D.imp
  apply D.ProductOf
  apply D.atom

def BorelRelation (d c w : M) : Prop := ∃ h, ProductOf h c c ∧ Sub d h ∧
    ∀ s, SquareSigma s h c w → d ∈ₘ s

theorem D.BorelRelation (d c w : α) :
    D fun v : α → M => BorelRelation (v d) (v c) (v w) := by
  unfold IU.SmallTests.BorelRelation
  apply D.ex
  apply D.conj
  apply D.ProductOf
  apply D.conj
  apply D.sub
  apply D.all
  apply D.imp
  apply D.SquareSigma
  apply D.atom

def Section (b d t c : M) : Prop := ∀ x, x ∈ₘ b ↔ (x ∈ₘ c ∧ Get d t x)

theorem D.Section (b d t c : α) :
    D fun v : α → M => Section (v b) (v d) (v t) (v c) := by
  unfold IU.SmallTests.Section
  apply D.all
  apply D.iff
  apply D.atom
  apply D.conj
  apply D.atom
  apply D.Get

def Nowhere (a c w : M) : Prop := Sub a c ∧ ∀ s, Word s w → ∃ t, Word t w ∧ Sub s t ∧
    ∀ x, x ∈ₘ a → ¬ Sub t x

theorem D.Nowhere (a c w : α) :
    D fun v : α → M => Nowhere (v a) (v c) (v w) := by
  unfold IU.SmallTests.Nowhere
  apply D.conj
  apply D.sub
  apply D.all
  apply D.imp
  apply D.Word
  apply D.ex
  apply D.conj
  apply D.Word
  apply D.conj
  apply D.sub
  apply D.all
  apply D.imp
  apply D.atom
  apply D.neg
  apply D.sub

def MeagerIn (a c w : M) : Prop := Sub a c ∧ ∃ f, Graph f w ∧
    (∀ i b, Get f i b → Nowhere b c w) ∧
    (∀ x, x ∈ₘ a → ∃ i b, Get f i b ∧ x ∈ₘ b)

theorem D.MeagerIn (a c w : α) :
    D fun v : α → M => MeagerIn (v a) (v c) (v w) := by
  unfold IU.SmallTests.MeagerIn
  apply D.conj
  apply D.sub
  apply D.ex
  apply D.conj
  apply D.Graph
  apply D.conj
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.Nowhere
  apply D.all
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.atom

def OpenIn (a c w : M) : Prop := Sub a c ∧ ∀ x, x ∈ₘ a → ∃ s, Word s w ∧ Sub s x ∧
    ∀ y, y ∈ₘ c → Sub s y → y ∈ₘ a

theorem D.OpenIn (a c w : α) :
    D fun v : α → M => OpenIn (v a) (v c) (v w) := by
  unfold IU.SmallTests.OpenIn
  apply D.conj
  apply D.sub
  apply D.all
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.Word
  apply D.conj
  apply D.sub
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.sub
  apply D.atom

def BaireIn (a c w : M) : Prop := Sub a c ∧ ∃ b e, OpenIn b c w ∧ MeagerIn e c w ∧
    ∀ x, (¬ x ∈ₘ e) → (x ∈ₘ a ↔ x ∈ₘ b)

theorem D.BaireIn (a c w : α) :
    D fun v : α → M => BaireIn (v a) (v c) (v w) := by
  unfold IU.SmallTests.BaireIn
  apply D.conj
  apply D.sub
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.OpenIn
  apply D.conj
  apply D.MeagerIn
  apply D.all
  apply D.imp
  apply D.neg
  apply D.atom
  apply D.iff
  apply D.atom
  apply D.atom

end IU.SmallTests
