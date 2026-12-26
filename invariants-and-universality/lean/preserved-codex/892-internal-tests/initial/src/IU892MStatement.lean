import IU892MPrefix

/-! The two printed arms have the same model, length, ordered prefix and arbitrary internal function. No code, regularity, external choice sequence or countable family is a parameter of the assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def VerticalNull (nu N c w : M) : Prop := BorelRelation N c w ∧
    ∀ r, r ∈ₘ c → ∃ b, Section b N r c ∧ NullBorel nu b c w

theorem D.VerticalNull (nu N c w : α) :
    D fun v : α → M => VerticalNull (v nu) (v N) (v c) (v w) := by
  unfold IU.SmallTests.VerticalNull
  apply D.conj
  apply D.BorelRelation
  apply D.all
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.Section
  apply D.NullBorel

def FirstArm (P n t c w : M) : Prop := ∀ mu, Probability mu c w →
    ∃ N, NullBorel mu N c w ∧ CoversFirst P n t N c w

theorem D.FirstArm (P n t c w : α) :
    D fun v : α → M => FirstArm (v P) (v n) (v t) (v c) (v w) := by
  unfold IU.SmallTests.FirstArm
  apply D.all
  apply D.imp
  apply D.Probability
  apply D.ex
  apply D.conj
  apply D.NullBorel
  apply D.CoversFirst

def SecondArm (P n t h c w : M) : Prop := ∀ u nu, MapTo u h c → Avoids P n u c w → Probability nu c w →
    ∃ N, VerticalNull nu N c w ∧ CoversSecond P n t u N c w

theorem D.SecondArm (P n t h c w : α) :
    D fun v : α → M => SecondArm (v P) (v n) (v t) (v h) (v c) (v w) := by
  unfold IU.SmallTests.SecondArm
  apply D.all
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.imp
  apply D.Avoids
  apply D.imp
  apply D.Probability
  apply D.ex
  apply D.conj
  apply D.VerticalNull
  apply D.CoversSecond

def SmallTestsAt (w : M) : Prop := ∀ c n P h d t, CantorSpace c w → Prefix P n c w →
    PowerOf h n c → ProductOf d h c → MapTo t d c → ManyThin P n t c w →
    FirstArm P n t c w ∧ SecondArm P n t h c w

theorem D.SmallTestsAt (w : α) :
    D fun v : α → M => SmallTestsAt (v w) := by
  unfold IU.SmallTests.SmallTestsAt
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.CantorSpace
  apply D.imp
  apply D.Prefix
  apply D.imp
  apply D.PowerOf
  apply D.imp
  apply D.ProductOf
  apply D.imp
  apply D.MapTo
  apply D.imp
  apply D.ManyThin
  apply D.conj
  apply D.FirstArm
  apply D.SecondArm

def InModel (w : M) : Prop := Omega w → AD w → SmallTestsAt w

theorem D.InModel (w : α) :
    D fun v : α → M => InModel (v w) := by
  unfold IU.SmallTests.InModel
  apply D.imp
  apply D.Omega
  apply D.imp
  apply D.AD
  apply D.SmallTestsAt

def ChoosingSmallTests (M : Type u) [L.Structure M] : Prop := ZF M → ∀ w : M, InModel w

theorem formula_for_claim (M : Type u) [L.Structure M] :
    ∃ φ : L.Sentence, φ.Realize M ↔ ∀ w : M, InModel w := by
  have h : D (fun _ : Empty → M => ∀ w : M, InModel w) := by
    apply D.all
    apply D.InModel
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ,hφ default⟩

#check ChoosingSmallTests
#check SmallTestsAt
#check FirstArm
#check SecondArm
#print axioms formula_for_claim

end IU.SmallTests
