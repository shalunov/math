import IU892MIntersection

/-! Modeled fields of the finite list and limit rule at lines 1405–1412. Every list position is an internal ordinal. Equal entries at distinct indices are counted separately. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def ListAt (A j k s : M) : Prop := ∃ f, Get A j f ∧ Get f k s

theorem D.ListAt (A j k s : α) :
    D fun v : α → M => ListAt (v A) (v j) (v k) (v s) := by
  unfold IU.SmallTests.ListAt
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.Get

def BankAt (A w : M) : Prop := Graph A w ∧ (∀ j f, Get A j f → Graph f w) ∧
    ∀ j k s, ListAt A j k s → ∃ b, b ∈ₘ w ∧ Positive b ∧ Graph s b

theorem D.BankAt (A w : α) :
    D fun v : α → M => BankAt (v A) (v w) := by
  unfold IU.SmallTests.BankAt
  apply D.conj
  apply D.Graph
  apply D.conj
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.Graph
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.ListAt
  apply D.ex
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.Positive
  apply D.Graph

def Accepting (a s x : M) : Prop := ∀ i, i ∈ₘ a ↔ (∃ E, Get s i E ∧ x ∈ₘ E)

theorem D.Accepting (a s x : α) :
    D fun v : α → M => Accepting (v a) (v s) (v x) := by
  unfold IU.SmallTests.Accepting
  apply D.all
  apply D.iff
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.Get
  apply D.atom

def CardAs (r a : M) : Prop := ∃ f, MapTo f r a ∧ InjectiveOn f ∧ ∀ i, i ∈ₘ a → ∃ k, Get f k i

theorem D.CardAs (r a : α) :
    D fun v : α → M => CardAs (v r) (v a) := by
  unfold IU.SmallTests.CardAs
  apply D.ex
  apply D.conj
  apply D.MapTo
  apply D.conj
  apply D.InjectiveOn
  apply D.all
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.Get

def Above (s x n d w : M) : Prop := ∃ a r b, Graph s b ∧ Accepting a s x ∧ r ∈ₘ w ∧
    CardAs r a ∧ RatLess n d r b

theorem D.Above (s x n d w : α) :
    D fun v : α → M => Above (v s) (v x) (v n) (v d) (v w) := by
  unfold IU.SmallTests.Above
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.Graph
  apply D.conj
  apply D.Accepting
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.CardAs
  apply D.RatLess

def LimitAt (A x w : M) : Prop := ∀ j n d, j ∈ₘ w → RatCode n d w → n ∈ₘ d →
    ∃ k, k ∈ₘ w ∧ ∀ l, l ∈ₘ w → (k = l ∨ k ∈ₘ l) → ∃ s, ListAt A j l s ∧ Above s x n d w

theorem D.LimitAt (A x w : α) :
    D fun v : α → M => LimitAt (v A) (v x) (v w) := by
  unfold IU.SmallTests.LimitAt
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.RatCode
  apply D.imp
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.atom
  apply D.all
  apply D.imp
  apply D.atom
  apply D.imp
  apply D.disj
  apply D.eq
  apply D.atom
  apply D.ex
  apply D.conj
  apply D.ListAt
  apply D.Above

def Hits (A x j k i : M) : Prop := ∃ s E, ListAt A j k s ∧ Get s i E ∧ x ∈ₘ E

theorem D.Hits (A x j k i : α) :
    D fun v : α → M => Hits (v A) (v x) (v j) (v k) (v i) := by
  unfold IU.SmallTests.Hits
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.ListAt
  apply D.conj
  apply D.Get
  apply D.atom

def Picks (A g h w : M) : Prop := MapTo g w w ∧ MapTo h w w ∧
    ∀ j k i, Get g j k → Get h j i → ∃ s E, ListAt A j k s ∧ Get s i E

theorem D.Picks (A g h w : α) :
    D fun v : α → M => Picks (v A) (v g) (v h) (v w) := by
  unfold IU.SmallTests.Picks
  apply D.conj
  apply D.MapTo
  apply D.conj
  apply D.MapTo
  apply D.all
  apply D.all
  apply D.all
  apply D.imp
  apply D.Get
  apply D.imp
  apply D.Get
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.ListAt
  apply D.Get

def ChosenAt (A g h x w : M) : Prop := ∃ j k i, j ∈ₘ w ∧ Get g j k ∧ Get h j i ∧ Hits A x j k i

theorem D.ChosenAt (A g h x w : α) :
    D fun v : α → M => ChosenAt (v A) (v g) (v h) (v x) (v w) := by
  unfold IU.SmallTests.ChosenAt
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.conj
  apply D.atom
  apply D.conj
  apply D.Get
  apply D.conj
  apply D.Get
  apply D.Hits

def Selected (P n A g h c w : M) : Prop := Picks A g h w ∧ ∃ a, Large P n a c w ∧
    ∀ x, MapTo x n c → (x ∈ₘ a ↔ ChosenAt A g h x w)

theorem D.Selected (P n A g h c w : α) :
    D fun v : α → M => Selected (v P) (v n) (v A) (v g) (v h) (v c) (v w) := by
  unfold IU.SmallTests.Selected
  apply D.conj
  apply D.Picks
  apply D.ex
  apply D.conj
  apply D.Large
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.iff
  apply D.atom
  apply D.ChosenAt

def Limiting (P n A c w : M) : Prop := ∃ a, Large P n a c w ∧
    ∀ x, MapTo x n c → (x ∈ₘ a ↔ LimitAt A x w)

theorem D.Limiting (P n A c w : α) :
    D fun v : α → M => Limiting (v P) (v n) (v A) (v c) (v w) := by
  unfold IU.SmallTests.Limiting
  apply D.ex
  apply D.conj
  apply D.Large
  apply D.all
  apply D.imp
  apply D.MapTo
  apply D.iff
  apply D.atom
  apply D.LimitAt

def SelectAt (P n c w : M) : Prop := ∀ A, BankAt A w → Limiting P n A c w → ∃ g h, Selected P n A g h c w

theorem D.SelectAt (P n c w : α) :
    D fun v : α → M => SelectAt (v P) (v n) (v c) (v w) := by
  unfold IU.SmallTests.SelectAt
  apply D.all
  apply D.imp
  apply D.BankAt
  apply D.imp
  apply D.Limiting
  apply D.ex
  apply D.ex
  apply D.Selected

end IU.SmallTests
