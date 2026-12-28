import IU4102Bounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P j m z o : V}

/- Successive observations, transfinite.tex tf:adsuccessive.
The relations are internal sets of ordered pairs on the actual top row. -/
def Observations (Q a θ K : V) :=
  fam K (el θ) ∧ ∀ i, i ∈ θ →
    (∀ p, row K i p → ∃ x y, row Q a x ∧ row Q a y ∧ pair p x y) ∧
    (∀ x, row Q a x → rel K i x x) ∧
    (∀ x y, rel K i x y → rel K i y x) ∧
    (∀ x y r, rel K i x y → rel K i y r → rel K i x r)

def Prefixes (Q a θ K F : V) :=
  fam F (fun i => le i θ) ∧ ∀ i, le i θ → ∀ x y,
    rel F i x y ↔ row Q a x ∧ row Q a y ∧ meet K i x y

def Restricted (K i A : V) := cls (el A) (rel K i)
def NoNext (Q a θ K o : V) := ∀ i, i ∈ θ → ∀ A,
  cls (row Q a) (meet K i) A → ¬ emb (row Q o) (Restricted K i A)
def Joint (Q a θ K : V) := ∃ A, cls (row Q a) (meet K θ) A ∧
  ∃ f, graph f (row Q a) (el A) ∧ inj f ∧ onto f (el A)

theorem Observations.legalEmpty (r : Observations Q a θ K) (v : void z) :
    legal Q a θ z K := ⟨r.1,r.2,fun p _ _ _ h => (v p h).elim⟩

theorem allIndices (H : ZF V) (θ : V) : internal (fun i => le i θ) :=
  adjunction H θ θ

theorem prefixesExist (H : ZF V) (dom : internal (row Q a)) (θ K : V) :
    ∃ F, Prefixes Q a θ K F := by
  obtain ⟨D,hD⟩ := dom
  obtain ⟨T,t⟩ := allIndices H θ
  obtain ⟨I,g,e⟩ := idGraph (A:=el T) (B:=fun i => le i θ) H
    ⟨T,fun _ => Iff.rfl⟩ (fun i h => (t i).mp h)
  obtain ⟨F,f,_,u⟩ := prefixFamily (D:=D) (P:=K) H g
  have et : el T = fun i => le i θ := funext fun i => propext (t i)
  refine ⟨F,et ▸ f,fun i hi x y => ?_⟩
  rw [u i i x y ((e _ _).mpr ⟨(t _).mpr hi,rfl⟩),hD,hD]

theorem prefixClassIff {F i A : V} (h : Prefixes Q a θ K F) (e : le i θ) :
    cls (row Q a) (rel F i) A ↔ cls (row Q a) (meet K i) A :=
  clsCongr fun x y hx hy => (h.2 i e x y).trans
    ⟨fun r => r.2.2,fun r => ⟨hx,hy,r⟩⟩

theorem singletonMeet {i T : V} (t : two T i i) : meet K T = rel K i := by
  funext x y; apply propext
  exact ⟨fun h => h i ((t i).mpr (.inl rfl)),fun h k hk =>
    (((t k).mp hk).elim id id).symm ▸ h⟩

theorem singleSub {i T : V} (t : two T i i) (e : i ∈ θ) : sub T θ :=
  fun k hk => (((t k).mp hk).elim id id).symm ▸ e

/-- The actual restricted quotient and the class map are sets in V. -/
def QuotientData (K i A U q : V) :=
  (∀ B, B ∈ U ↔ Restricted K i A B) ∧ graph q (el A) (el U) ∧ onto q (el U) ∧
  (∀ x y, x ∈ A → y ∈ A → (kernel q x y ↔ rel K i x y)) ∧
  ∀ x B, val q x B → ∀ y, y ∈ B ↔ y ∈ A ∧ rel K i x y

theorem restrictedExists (H : ZF V) {i A : V} (r : Observations Q a θ K)
    (hi : i ∈ θ) (c : cls (row Q a) (meet K i) A) :
    ∃ U q, QuotientData K i A U q := by
  obtain ⟨T,t⟩ := H.2.2.2.1 i i
  obtain ⟨_,_,ca⟩ := c
  have b (x : V) (hx : x ∈ A) := ((ca x).mp hx).1
  have h : MeetEquivOn A K T := by
    unfold MeetEquivOn
    rw [singletonMeet t]
    exact ⟨fun x hx => (r.2 i hi).2.1 x (b _ hx),
      fun x y _ _ => (r.2 i hi).2.2.1 x y,
      fun x y v _ _ _ => (r.2 i hi).2.2.2 x y v⟩
  obtain ⟨q,g,s,k,e⟩ := classGraph H h.1 h.2.1 h.2.2
  obtain ⟨U,u⟩ := diagramClassSet H g s
  rw [singletonMeet t] at u g s k e
  have eq : cls (el A) (rel K i) = el U := funext fun B => propext (u B).symm
  exact ⟨U,q,u,eq ▸ g,eq ▸ s,k,e⟩

theorem nextOnObjects (H : ZF V) (r : Observations Q a θ K) {F : V}
    (h : Prefixes Q a θ K F) :
    NoNext Q a θ K o ↔ ∀ i, i ∈ θ → ∀ A, cls (row Q a) (rel F i) A →
      ∀ U q, QuotientData K i A U q → ¬emb (row Q o) (el U) := by
  constructor
  · intro n i hi A c U q d b
    apply n i hi A ((prefixClassIff h (.inl hi)).mp c)
    have eu : el U = Restricted K i A := funext fun B => propext (d.1 B)
    exact eu ▸ b
  · intro v i hi A c b
    obtain ⟨U,q,d⟩ := restrictedExists H r hi c
    apply v i hi A ((prefixClassIff h (.inl hi)).mpr c) U q d
    have eu : Restricted K i A = el U := funext fun B => propext (d.1 B).symm
    exact eu ▸ b
end IU4104.Successive
