import IU11121ModelTests

/-! Internal parameters for Theorem 11.12.1. No structure contains a
spectrum, a transitive model, a truth theorem or an existence oracle. -/
namespace IU11121
open IU16410
universe u
variable (M : Sets.{u})

def Sampler (i b l y c Q p d t : M.obj) : Prop :=
  Product M i b i b p d ∧ Meas M p d y c t ∧
    ∀ x a, M.mem x i → M.mem a c →
      ∃ s, M.mem s b ∧ M.app l s = M.app (M.app Q x) a ∧
        ∀ z, M.mem z s ↔ M.mem z i ∧ M.mem (M.app t (M.ordered x z)) a

def Read (i y s t f : M.obj) : Prop :=
  M.Map f i y ∧ ∀ x, M.mem x i → M.app f x = M.app t (M.ordered x (M.app s x))

def CommonSeed (i b l : M.obj) : Prop :=
  ∃ s, M.Map s i i ∧
    ∀ y c p d Q, Standard M i b y c → Product M i b y c p d →
      Kernel M i b y c Q →
        ∃ w e t f, Sampler M i b l y c Q w e t ∧ Read M i y s t f ∧
          ∀ μ, Probability M i b μ → Atomless M i μ → Realizes M i b y p d μ Q f

def Spectrum (i b l : M.obj) (condition : M.obj → M.obj → Prop) : Prop :=
  ∀ y c p d Q, Standard M i b y c → Product M i b y c p d →
    Kernel M i b y c Q →
      ((∃ f, Realizes M i b y p d l Q f) ↔
        AE M i b l (fun x => condition y (M.app Q x)))

def ForGraphs (i b l : M.obj) (P : M.obj → (M.obj → Prop) → Prop) : Prop :=
  ∀ y c p d f, Standard M i b y c → Product M i b y c p d →
    M.Map f i y → P d (Graph M i b y p d l f)

def HasExtreme (d : M.obj) (F : M.obj → Prop) : Prop := ∃ ρ, Extreme M d F ρ

def First (i b l : M.obj) : Prop :=
  Leb M i b l ∧ AllExtensions M i b l ∧ Spectrum M i b l (Pure M) ∧
    ForGraphs M i b l (DenseExtreme M)

def Second (i b l : M.obj) : Prop :=
  Leb M i b l ∧ AllExtensions M i b l ∧ Spectrum M i b l (HasAtom M) ∧
    ForGraphs M i b l (HasExtreme M) ∧ ¬ ForGraphs M i b l (DenseExtreme M)

def Third (i b l : M.obj) : Prop :=
  Leb M i b l ∧ AllExtensions M i b l ∧
    (∀ y c p d Q, Standard M i b y c → Product M i b y c p d →
      Kernel M i b y c Q → ∃ f, Realizes M i b y p d l Q f) ∧
    ¬ ForGraphs M i b l (HasExtreme M) ∧ CommonSeed M i b l

/-- The product event of agreeing with an internal finite assignment. -/
def Cylinder (space u a e : M.obj) : Prop :=
  ∀ r, M.mem r e ↔ M.mem r space ∧ ∀ j, M.mem j u → M.app r j = M.app a j

def FiniteSubset (u j : M.obj) : Prop :=
  M.sub u j ∧ ∃ n, M.mem n M.omega ∧ M.Equinum u n

/-- Each finite pattern on the same set of bits has the same probability.
There is no external finiteness requirement on that set. -/
def FairProduct (k j space b ν : M.obj) : Prop :=
  ProdSet M k M.omega j ∧ (∀ r, M.mem r space ↔ M.Map r j M.two) ∧
    Generated M space b (fun e =>
      ∃ u a, FiniteSubset M u j ∧ M.Map a u M.two ∧ Cylinder M space u a e) ∧
    Probability M space b ν ∧
    ∀ u a a' e e', FiniteSubset M u j →
      M.Map a u M.two → M.Map a' u M.two →
      Cylinder M space u a e → Cylinder M space u a' e' → M.app ν e = M.app ν e'

def Positive (b ν p : M.obj) : Prop := M.mem p b ∧ M.app ν p ≠ M.empty

def Stronger (ν p q : M.obj) : Prop :=
  ∃ t, Diff M p q t ∧ M.app ν t = M.empty

def Dense (b ν D : M.obj) : Prop :=
  (∀ p, M.mem p D → Positive M b ν p) ∧
  ∀ p, Positive M b ν p → ∃ q, M.mem q D ∧ Stronger M ν q p

/-- The ground embeds as an initial membership substructure. Conditions
are positive events, with inclusion modulo the product null ideal.
Val is the existing IU16410 recursive name valuation in the extension. -/
structure RandomOver (A B : ZFCModel.{u}) (k : A.obj) where
  bits : A.obj
  space : A.obj
  events : A.obj
  ν : A.obj
  product : FairProduct A.toSets k bits space events ν
  old : A.obj → B.obj
  inj : ∀ x y, old x = old y → x = y
  membership : ∀ a z, B.mem z (old a) ↔ ∃ x, A.mem x a ∧ old x = z
  G : B.obj
  nonempty : ∃ p, B.mem (old p) G
  conditions : ∀ z, B.mem z G → ∃ p, Positive A.toSets events ν p ∧ old p = z
  weaker : ∀ p q, B.mem (old p) G → Positive A.toSets events ν q →
    Stronger A.toSets ν p q → B.mem (old q) G
  directed : ∀ p q, B.mem (old p) G → B.mem (old q) G → ∃ r,
    B.mem (old r) G ∧ Stronger A.toSets ν r p ∧ Stronger A.toSets ν r q
  meets : ∀ D, Dense A.toSets events ν D → ∃ p, A.mem p D ∧ B.mem (old p) G
  valuation : ∀ x, ∃ τ, B.Val G (old τ) x

/-- The first two models are linked, not independent existential witnesses. -/
def ThreeModels : Prop :=
  ∃ A B H C : ZFCModel.{0},
    Nonempty (RandomOver A B A.omegaOne) ∧ H.GCH ∧
    Nonempty (RandomOver H C H.omegaTwo) ∧
    C.Equinum (C.power C.omega) C.omegaTwo ∧
    (∃ i b l, First A.toSets i b l) ∧
    (∃ i b l, Second B.toSets i b l) ∧
    (∃ i b l, Third C.toSets i b l)

/-- Target proposition, deliberately given no proof declaration here. -/
def RealizationSpectra : Prop := ConZFC → ThreeModels

/-- A rectangle of the actual law: the same readout also realizes its
Lebesgue instance. -/
theorem commonSeed_specialize {S : Sets.{u}} {i b l : S.obj}
    (seed : CommonSeed S i b l) (prob : Probability S i b l) (diffuse : Atomless S i l)
    (y c p d Q : S.obj) (std : Standard S i b y c)
    (prod : Product S i b y c p d) (ker : Kernel S i b y c Q) :
    ∃ f, Realizes S i b y p d l Q f := by
  obtain ⟨s,_,all⟩ := seed
  obtain ⟨_,_,_,f,_,_,h⟩ := all y c p d Q std prod ker
  exact ⟨f,h l prob diffuse⟩

#check RealizationSpectra
#print ThreeModels
#print axioms commonSeed_specialize
end IU11121
