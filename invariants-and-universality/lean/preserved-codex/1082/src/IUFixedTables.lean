import IUFixedNames
import IUFixedPower
import IUFixedBounded

/-!
# Tables of names for bounded calculations

An index is an element of an ordinary ground set. A column lists one
name at each index, and an event lists the conditions witnessing a test
at each index. The tables manipulate names before any valuation is taken.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet

namespace Tables

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies

inductive Rule
  | diagonal | extend | last | buildPair | equality | inclusion
  | meet | complement | decideEvent | project

def atom (t : Tm → Tm → Tm → Tm → Tm → Fm) : Formula :=
  (A fun c => A fun o => A fun d => A fun f => A fun g => A fun s =>
    separate s fun e => Eb d fun i => Eb c fun p =>
      e ≐ₘ pack i p ∧ₘ E fun x => E fun y =>
        pack i x ∊ₘ f ∧ₘ pack i y ∊ₘ g ∧ₘ t c o p x y) 0

def avoids (c o f i p : Tm) : Fm :=
  Ab c fun q => pack q p ∊ₘ o ⟹ₘ negation (pack i q ∊ₘ f)

def Rule.sentence : Rule → Formula
  | .diagonal => (A fun d => A fun s => separate s fun e =>
      Eb d fun i => e ≐ₘ pack i i) 0
  | .extend => (A fun d => A fun u => A fun f => A fun s => separate s fun e =>
      Eb d fun i => Eb u fun j => E fun x =>
        e ≐ₘ pack (pack i j) x ∧ₘ pack i x ∊ₘ f) 0
  | .last => (A fun d => A fun u => A fun s => separate s fun e =>
      Eb d fun i => Eb u fun j => e ≐ₘ pack (pack i j) j) 0
  | .buildPair => (A fun c => A fun f => A fun g => replaceBy fun i e =>
      E fun x => E fun y => E fun w =>
        pack i x ∊ₘ f ∧ₘ pack i y ∊ₘ g ∧ₘ NameSchema.ordTest c x y w ∧ₘ e ≐ₘ pack i w) 0
  | .equality => atom forced
  | .inclusion => atom forcesMem
  | .meet => (A fun f => A fun g => separate f fun e => e ∊ₘ g) 0
  | .complement => (A fun c => A fun o => A fun d => A fun f => A fun s =>
      separate s fun e => Eb d fun i => Eb c fun p =>
        e ≐ₘ pack i p ∧ₘ avoids c o f i p) 0
  | .decideEvent => (A fun c => A fun o => A fun f => A fun i =>
      separate c fun p => pack i p ∊ₘ f ∨ₘ avoids c o f i p) 0
  | .project => (A fun c => A fun o => A fun d => A fun u => A fun f => A fun t =>
      A fun s => separate s fun e => Eb d fun i => Eb c fun q =>
        e ≐ₘ pack i q ∧ₘ E fun a => Eb u fun j => Eb c fun r =>
          pack i a ∊ₘ f ∧ₘ pack j r ∊ₘ a ∧ₘ pack q r ∊ₘ o ∧ₘ pack (pack i j) q ∊ₘ t) 0

def rules : List Rule := [.diagonal,.extend,.last,.buildPair,.equality,.inclusion,
  .meet,.complement,.decideEvent,.project]

theorem closed (r : Rule) : r.sentence.Scoped 0 := by cases r <;> decide

abbrev Z := ZFSet.{0}

def Column (M D : Z) (f : Z → Z) : Prop :=
  ∃ F ∈ M, ∀ i ∈ D, ∀ x, pair i x ∈ F ↔ x = f i

def Event (M D C O : Z) (G : Set (↥C)) (f : Z → Prop) : Prop :=
  ∃ F ∈ M, ∀ i ∈ D,
    (∀ p q : ↥C, pair i p.val ∈ F → pair q.val p.val ∈ O → pair i q.val ∈ F) ∧
    (f i ↔ ∃ p ∈ G, pair i p.val ∈ F)

def fiber (F : Z) := sUnion (sUnion F)
theorem rhs {i x F : Z} (h : pair i x ∈ F) : x ∈ fiber F :=
  mem_sUnion.mpr ⟨{i,x},mem_sUnion.mpr ⟨_,h,mem_pair.mpr (.inr rfl)⟩,mem_pair.mpr (.inr rfl)⟩

def fst (z : Z) : Z := by
  classical
  exact if h : ∃ i j, z = pair i j then h.choose else ∅
def snd (z : Z) : Z := by
  classical
  exact if h : ∃ i j, z = pair i j then h.choose_spec.choose else ∅
@[simp] theorem fst_pair (i j : Z) : fst (pair i j) = i := by
  have h : ∃ x y, pair i j = pair x y := ⟨i,j,rfl⟩
  rw [fst,dite_eq_left h]
  exact (pair_inj.mp h.choose_spec.choose_spec).1.symm
@[simp] theorem snd_pair (i j : Z) : snd (pair i j) = j := by
  have h : ∃ x y, pair i j = pair x y := ⟨i,j,rfl⟩
  rw [snd,dite_eq_left h]
  exact (pair_inj.mp h.choose_spec.choose_spec).2.symm

end Tables
open Tables

def tableSentences : List Formula := rules.map Rule.sentence
theorem tableClosed (s : Formula) (hs : s ∈ tableSentences) : s.Scoped 0 := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hs
  exact closed r

namespace Tables
variable {M D U : Z} (P : InternalForcing M) (hM : ModelsGround M)
    (h : ∀ s ∈ tableSentences, s.Realize M []) (hD : D ∈ M)
    {f g : Z → Z}
include P hM h

theorem ev (r : Rule) : r.sentence.eval M [] := by
  have hr : r ∈ rules := by cases r <;> simp [rules]
  exact (realize_iff P (hM.base P) _ (closed r)).mp (h _ (List.mem_map.mpr ⟨r,hr,rfl⟩))

include hD
theorem diagonal : Column M D id := by
  have S : ∀ d ∈ M, ∀ s ∈ M, ∃ F ∈ M, ∀ e ∈ M, e ∈ F ↔ e ∈ s ∧ ∃ i ∈ d, e = pair i i :=
    ev P hM h .diagonal
  have b := (hM.checkFragment P).prod hD hD
  obtain ⟨F,hF,eF⟩ := S _ hD _ b
  refine ⟨F,hF,fun i hi x => ?_⟩
  constructor
  · intro hx
    obtain ⟨_,j,_,he⟩ := (eF _ (P.down hF hx)).mp hx
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    rfl
  · intro eq
    subst x
    have hp := pair_mem_prod.mpr ⟨hi,hi⟩
    exact (eF _ (P.down b hp)).mpr ⟨hp,i,hi,rfl⟩

omit h in
theorem constant {x : Z} (hx : x ∈ M) : Column M D (fun _ => x) := by
  have B := (hM.checkFragment P).toGroundBase
  exact ⟨_,B.prod hD (B.singleton hx),fun i hi y => by
    rw [pair_mem_prod,mem_singleton,and_iff_right hi]⟩

theorem extend (hU : U ∈ M) (hf : Column M D f) :
    Column M (prod D U) (fun z => f (fst z)) := by
  obtain ⟨T,hT,eT⟩ := hf
  have B := (hM.checkFragment P).toGroundBase
  have S : ∀ d ∈ M, ∀ u ∈ M, ∀ t ∈ M, ∀ s ∈ M, ∃ F ∈ M, ∀ e ∈ M, e ∈ F ↔
      e ∈ s ∧ ∃ i ∈ d, ∃ j ∈ u, ∃ x ∈ M, e = pair (pair i j) x ∧ pair i x ∈ t :=
    ev P hM h .extend
  have ht := B.sUnion (B.sUnion hT)
  have hb := B.prod (B.prod hD hU) ht
  obtain ⟨F,hF,eF⟩ := S _ hD _ hU _ hT _ hb
  refine ⟨F,hF,?_⟩
  intro z hz x
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp hz
  simp only [fst_pair]
  constructor
  · intro hx
    obtain ⟨_,i',_,j',_,x',_,he,ht'⟩ := (eF _ (P.down hF hx)).mp hx
    obtain ⟨e,rfl⟩ := pair_inj.mp he
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact (eT i hi _).mp ht'
  · intro eq
    subst x
    have hfi := (eT i hi _).mpr rfl
    have hy := rhs hfi
    have he := pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hi,hj⟩,hy⟩
    exact (eF _ (P.down hb he)).mpr ⟨he,i,hi,j,hj,_,P.down ht hy,rfl,hfi⟩

theorem last (hU : U ∈ M) : Column M (prod D U) snd := by
  have S : ∀ d ∈ M, ∀ u ∈ M, ∀ s ∈ M, ∃ F ∈ M, ∀ e ∈ M, e ∈ F ↔
      e ∈ s ∧ ∃ i ∈ d, ∃ j ∈ u, e = pair (pair i j) j := ev P hM h .last
  have B := (hM.checkFragment P).toGroundBase
  have hb := B.prod (B.prod hD hU) hU
  obtain ⟨F,hF,eF⟩ := S _ hD _ hU _ hb
  refine ⟨F,hF,?_⟩
  intro z hz x
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp hz
  rw [snd_pair]
  constructor
  · intro hx
    obtain ⟨_,i',_,j',_,he⟩ := (eF _ (P.down hF hx)).mp hx
    exact (pair_inj.mp he).2.trans (pair_inj.mp (pair_inj.mp he).1).2.symm
  · intro eq
    subst x
    have he := pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hi,hj⟩,hj⟩
    exact (eF _ (P.down hb he)).mpr ⟨he,i,hi,j,hj,rfl⟩

open NameSchema

theorem buildPair (hf : Column M D f) (hg : Column M D g) :
    Column M D (fun i => ord P (f i) (g i)) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨T,hT,eT⟩ := hg
  have B := (hM.checkFragment P).toGroundBase
  let φ (i e : Z) := ∃ x ∈ M, ∃ y ∈ M, ∃ w ∈ M,
    pair i x ∈ F ∧ pair i y ∈ T ∧ OrdTest M P.carrier x y w ∧ e = pair i w
  have R : CheckFormula.Replace M φ :=
    (show ∀ c ∈ M, ∀ a ∈ M, ∀ b ∈ M, CheckFormula.Replace M (fun i e =>
      ∃ x ∈ M, ∃ y ∈ M, ∃ w ∈ M, pair i x ∈ a ∧ pair i y ∈ b ∧
      OrdTest M c x y w ∧ e = pair i w) from ev P hM h .buildPair)
      _ P.carrier_mem _ hF _ hT
  have output (i) (hi : i ∈ D) :
      pair i (ord P (f i) (g i)) ∈ M ∧ φ i (pair i (ord P (f i) (g i))) := by
    have hx := (eF i hi _).mpr rfl
    have hy := (eT i hi _).mpr rfl
    have hfx := P.down (B.sUnion (B.sUnion hF)) (rhs hx)
    have hgy := P.down (B.sUnion (B.sUnion hT)) (rhs hy)
    have hw := up_mem P B (up_mem P B hfx hfx) (up_mem P B hfx hgy)
    exact ⟨B.pair (P.down hD hi) hw,_,hfx,_,hgy,_,hw,hx,hy,
      (ord_iff P B hfx hgy hw).mpr rfl,rfl⟩
  have unique (i) (hi : i ∈ D) (e) (hφ : φ i e) : e = pair i (ord P (f i) (g i)) := by
    obtain ⟨x,hx,y,hy,w,hw,h₁,h₂,h₃,rfl⟩ := hφ
    rw [(ord_iff P B hx hy hw).mp h₃,(eF _ hi _).mp h₁,(eT _ hi _).mp h₂]
  obtain ⟨L,hL,eL⟩ := R D hD (fun i hi =>
    ⟨_,(output i hi).1,(output i hi).2,fun e _ => unique i hi e⟩)
  refine ⟨L,hL,fun i hi x => ?_⟩
  constructor
  · intro he
    obtain ⟨j,hj,hφ⟩ := (eL _ (P.down hL he)).mp he
    obtain ⟨rfl,e⟩ := pair_inj.mp (unique j hj _ hφ)
    exact e
  · intro eq
    subst x
    exact (eL _ (output i hi).1).mpr ⟨i,hi,(output i hi).2⟩

end Tables
end IU1082.Conventional
