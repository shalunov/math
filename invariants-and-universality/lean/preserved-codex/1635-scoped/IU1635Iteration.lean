import IU1635Defs

/-! §16.3.5(b). Literal short-support data from Sh:175a, §§1.4–1.9.
The forcing is presented by its explicit dense order. The simultaneous
equations below test only genuine proper prefixes, so they determine
legality by ordinal induction. No comparison, embedding or closure
assertion occurs in the definition of the iteration. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}}
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V

structure Data (θ ν : Cardinal.{u}) where
  graph : FirstGraph (Stage (succ ν)) ν
  entries : Set (Stage θ × ExactAtom (Stage (succ ν)))
  small : #entries < ν

instance : Preorder (Data θ ν) where
  le p q := p.graph ≤ q.graph ∧ q.entries ⊆ p.entries
  le_refl _ := ⟨le_rfl, Subset.rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩

def cut (i : T) (d : Data θ ν) : Data θ ν :=
  ⟨d.graph, {z ∈ d.entries | z.1 < i},
    (mk_le_mk_of_subset (sep_subset _ _)).trans_lt d.small⟩

/-- Use downward predicates on the ambient syntax. Their values on
legal earlier conditions are fixed by the signed stage equations. -/
structure Gates (θ ν : Cardinal.{u}) where
  one : Stage θ → ExactAtom (Stage (succ ν)) → LowerSet (Prep θ ν × Data θ ν)
  two : Stage θ → ExactAtom (Stage (succ ν)) → ExactAtom (Stage (succ ν)) →
    LowerSet (Prep θ ν × Data θ ν)

namespace Gates
variable (g : Gates θ ν)

def Legal (p : P) (d : Data θ ν) : Prop :=
  ∀ i a, (i,a) ∈ d.entries →
    (p,cut i d) ∈ g.one i a ∧ ∀ b, (i,b) ∈ d.entries → (p,cut i d) ∈ g.two i a b

abbrev OrderAt (S : Set T) :=
  {x : P × Data θ ν // (∀ z ∈ x.2.entries, z.1 ∈ S) ∧ g.Legal x.1 x.2}

abbrev Before (i : T) := g.OrderAt (Iio i)
abbrev Full := g.OrderAt univ

def head (S : Set T) : PrefixHead T (g.OrderAt S) ν where
  read x := (x.val.1,x.val.2.graph)
  mono := fun _ _ h => ⟨h.1, h.2.1⟩
  lift := by
    rintro ⟨⟨p,d⟩,hs,h⟩ ⟨q,f⟩ hq
    let e : Data θ ν := {d with graph := f}
    have he (i : T) : (q, cut i e) ≤ (p, cut i d) := ⟨hq.1,hq.2,Subset.rfl⟩
    have hl : g.Legal q e := by
      intro i a ha
      exact ⟨(g.one i a).lower (he i) (h i a ha).1,
        fun b hb => (g.two i a b).lower (he i) ((h i a ha).2 b hb)⟩
    exact ⟨⟨(q,e),hs,hl⟩,⟨hq.1,hq.2,Subset.rfl⟩,rfl⟩

def live (d : Data θ ν) : B := ⨆ p : {p : P // g.Legal p d}, condition p.val

def denseName : Name B := .sup (Data θ ν) (fun d => check (IU1632.Raw.label d)) g.live

theorem denseName_read (d : Data θ ν) :
    mem (check (IU1632.Raw.label d)) g.denseName = g.live d :=
  ground_indicator_read _ IU1632.Raw.label_inj _ _

/-- The original stationary row indexed by i controls the window.
Each guest R is a name in the completion of its actual proper prefix. -/
def Signed : Prop :=
  ∀ i : T, ∃ (H : Name B) (M : V → ActualStation H)
    (R : Name (PosetRO (g.Before i))),
    NamedTransitive H ∧
    (∃ (I : Type u) (params : I → Name B), ∀ j : V,
      ActualStationExtension H params i j (fun k => M k.val) (M j)) ∧
    (∀ x y : V, checkedGraphRead (succ ν).ord (succ ν).ord R x y =
      checkedGraphRead (succ ν).ord (succ ν).ord R y x) ∧
    (∀ x : V, checkedGraphRead (succ ν).ord (succ ν).ord R x x = ⊤) ∧
    ∀ p : g.Before i,
      (∀ a : Atom, p.val ∈ g.one i a ↔
        condition p ≤ stageOneTest (g.head (Iio i)) M a) ∧
      ∀ a b : Atom, p.val ∈ g.two i a b ↔
        condition p ≤ stageTwoTest (g.head (Iio i)) R a b

def host : BooleanSimpleGraph (PosetRO g.Full) V := by
  classical
  let f := g.head univ
  have sym (x y : V) : f.edge x y ≤ f.edge y x :=
    iSup_le fun p => f.edge_pos p.val ((f.read p.val).2.symmetric p.property)
  exact ⟨fun x y => if x = y then ⊥ else f.edge x y,
    fun x y => by
      by_cases h : x = y
      · subst y
        rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), (sym x y).antisymm (sym y x)],
    fun _ => ite_eq_left rfl⟩

/-- In the prep extension, names for a decreasing sequence of live
conditions have a live lower bound. The relation on the raw alphabet
is literal reverse inclusion together with induced graph extension. -/
def Closed : Prop :=
  ∀ (o : Ordinal.{u}), o.card < ν → ∀ (a : o.ToType → IU1632.Index B (Data θ ν)) (c : B),
    (∀ i d, c ⊓ (a i).piece d ≤ g.live d) →
    (∀ i j, i ≤ j → ∀ x y, c ⊓ (a i).piece x ⊓ (a j).piece y ≠ ⊥ → y ≤ x) →
    c ≤ ⨆ w, g.live w ⊓ ⨅ i, ⨆ d : {d : Data θ ν // w ≤ d}, (a i).piece d.val

def Size : Prop :=
  #(Data θ ν) ≤ θ ∧ ∃ e : T ↪ Data θ ν, ∀ i, g.live (e i) = ⊤

def CC : Prop := ActivatedNamedComparable V (Data θ ν) g.live

end Gates

def Positive (θ ν : Cardinal.{u}) : Prop :=
  ∃ g : Gates θ ν, g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
    Universal g.Full (succ ν) g.host ∧ Powers g.Full (succ ν) θ ν ∧
    Guesses g.Full (succ ν) ν (ladderSet (succ ν) ν)

def LockedBlock (Λ θ ν : Cardinal.{u}) : Prop :=
  Preparation Λ θ ν ∧ Negative Λ θ ν ∧ Positive θ ν

end IU1635
