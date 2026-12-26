import IU1772Complete
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! §17.1.2 (uni:val:B), Boundary-of-Universality.tex 3844–3861,
3925–3933 and 5383–5384. Two full ground products, the exact Boolean
comparison, and a separate ordinary theorem reducing unrestricted vertex
types to a common roster. Generic model interpretation is not asserted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace IU1712

section
open Cardinal SimpleGraph

inductive Arrow where
  | ordinary | valency | forest

variable {V W Z : Type u} {r : Cardinal.{u}} {m : Arrow}
  {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph Z}

def Allowed (m : Arrow) (r : Cardinal.{u}) (G : SimpleGraph V) : Prop :=
  #V ≤ r ∧ (∀ x, #(G.neighborSet x) < r) ∧ (m = .forest → G.IsAcyclic)

def Receives (m : Arrow) (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : G ↪g H, (m ≠ .ordinary → ∀ x, #(H.neighborSet (f x)) = #(G.neighborSet x)) ∧
    (m = .forest → ∀ x y, H.edist (f x) (f y) = G.edist x y)

theorem Receives.trans (a : Receives m G H) (b : Receives m H K) : Receives m G K := by
  obtain ⟨f,d,p⟩ := a
  obtain ⟨g,e,q⟩ := b
  refine ⟨⟨f.toEmbedding.trans g.toEmbedding,?_⟩,
    fun h x => (e h (f x)).trans (d h x),fun h x y => (q h (f x) (f y)).trans (p h x y)⟩
  exact g.map_adj_iff.trans f.map_adj_iff

/-- Vertices outside the image are isolated. Every walk between old vertices lifts. -/
private theorem liftWalk (e : V ↪ W) {a b : W} (p : (G.map e).Walk a b)
    (x y : V) (hx : e x = a) (hy : e y = b) :
    ∃ q : G.Walk x y, (q.map (SimpleGraph.Embedding.map e G).toHom).copy hx hy = p := by
  induction p generalizing x y with
  | nil =>
    obtain rfl := e.injective (hx.trans hy.symm)
    subst_vars
    exact ⟨.nil,rfl⟩
  | @cons a b c h p ih =>
    subst a c
    obtain ⟨z,w,ha,he,rfl⟩ := (map_adj e G _ _).mp h
    obtain rfl := e.injective he
    obtain ⟨q,hq⟩ := ih w y rfl rfl
    subst p
    exact ⟨.cons ha q,rfl⟩

theorem pad_distance (e : V ↪ W) (x y : V) :
    (G.map e).edist (e x) (e y) = G.edist x y := by
  refine le_antisymm (le_iInf fun p => ?_) (le_iInf fun p => ?_)
  · have h := (p.map (SimpleGraph.Embedding.map e G).toHom).edist_le
    rw [Walk.length_map] at h
    exact h
  · obtain ⟨q,hq⟩ := liftWalk e p x y rfl rfl
    subst p
    have h := q.edist_le
    rw [← Walk.length_map (SimpleGraph.Embedding.map e G).toHom q] at h
    exact h

theorem pad_forest (e : V ↪ W) (h : G.IsAcyclic) : (G.map e).IsAcyclic := by
  intro a p hp
  have ha : ∃ x, e x = a := by
    cases p with
    | nil => exact (Walk.not_isCycle_nil hp).elim
    | cons b _ =>
      obtain ⟨x,_,_,hx,_⟩ := (map_adj e G _ _).mp b
      exact ⟨x,hx⟩
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨q,hq⟩ := liftWalk e p x x rfl rfl
  subst p
  exact h q (Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.map e G).toHom) hp)

theorem pad_inc (m : Arrow) (G : SimpleGraph V) (e : V ↪ W) :
    Receives m G (G.map e) := by
  refine ⟨SimpleGraph.Embedding.map e G, fun _ x => ?_, fun _ x y => pad_distance e x y⟩
  rw [SimpleGraph.Embedding.map_apply,neighborSet_map,mk_image_eq e.injective]

abbrev Roster (r : Cardinal.{u}) := r.ord.ToType

theorem pad (hr : 0 < r) (h : Allowed m r G) :
    ∃ T : SimpleGraph (Roster r), Allowed m r T ∧ Receives m G T := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp (h.1.trans_eq (mk_ord_toType r).symm)
  refine ⟨G.map e,⟨(mk_ord_toType r).le,?_,fun hm => pad_forest e (h.2.2 hm)⟩,pad_inc m G e⟩
  intro a
  by_cases ha : ∃ x, e x = a
  · obtain ⟨x,rfl⟩ := ha
    rw [neighborSet_map,mk_image_eq e.injective]
    exact h.2.1 x
  have empty : (G.map e).neighborSet a = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨x,_,_,hx,_⟩ := (map_adj e G a b).mp hb
    exact ha ⟨x,hx⟩
  rw [empty,Cardinal.mk_eq_zero _]
  exact hr

def Covers (m : Arrow) (r : Cardinal.{u}) (J : Type u) : Prop :=
  ∃ (T : J → Type u) (H : ∀ j, SimpleGraph (T j)), (∀ j, Allowed m r (H j)) ∧
    ∀ (X : Type u) (A : SimpleGraph X), Allowed m r A → ∃ j, Receives m A (H j)

def RosterCovers (m : Arrow) (r : Cardinal.{u}) (J : Type u) : Prop :=
  ∃ H : J → SimpleGraph (Roster r), (∀ j, Allowed m r (H j)) ∧
    ∀ A : SimpleGraph (Roster r), Allowed m r A → ∃ j, Receives m A (H j)

theorem covers_iff_roster (hr : 0 < r) (m : Arrow) (J : Type u) :
    Covers m r J ↔ RosterCovers m r J := by
  constructor
  · rintro ⟨T,H,h,c⟩
    choose K k e using fun j => pad hr (h j)
    refine ⟨K,k,fun A a => ?_⟩
    obtain ⟨j,f⟩ := c _ A a
    exact ⟨j,f.trans (e j)⟩
  · rintro ⟨H,h,c⟩
    refine ⟨fun _ => Roster r,H,h,fun X A a => ?_⟩
    obtain ⟨B,b,f⟩ := pad hr a
    obtain ⟨j,g⟩ := c B b
    exact ⟨j,f.trans g⟩

def number (m : Arrow) (r : Cardinal.{u}) : Cardinal.{u} :=
  sInf {k | ∃ J : Type u, #J = k ∧ Covers m r J}

theorem number_roster (hr : 0 < r) (m : Arrow) :
    number m r = sInf {k | ∃ J : Type u, #J = k ∧ RosterCovers m r J} := by
  simp only [number,covers_iff_roster hr]
end

section
open Cardinal SimpleGraph

/-- Reindexing a cover along a surjection allows every larger budget.
The positive lower bound ensures that the chosen family is inhabited. -/
theorem threshold {F : Type u → Prop} {a : Cardinal.{u}} (pos : 0 < a)
    (extend : ∀ {I J : Type u} (π : J → I), Function.Surjective π → F I → F J)
    (ex : ∃ I, F I)
    (eq : sInf {k | ∃ I : Type u, #I = k ∧ F I} = a) (J : Type u) :
    F J ↔ a ≤ #J := by
  constructor
  · intro h
    exact eq.ge.trans (csInf_le' (s := {k | ∃ I : Type u, #I = k ∧ F I}) ⟨J,rfl,h⟩)
  intro h
  obtain ⟨K,hK⟩ := ex
  have hn : {k | ∃ I : Type u, #I = k ∧ F I}.Nonempty := ⟨_,K,rfl,hK⟩
  obtain ⟨I,hI,f⟩ := csInf_mem hn
  have e : #I = a := hI.trans eq
  have : Nonempty I := mk_ne_zero_iff.mp (e.trans_ne pos.ne')
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp (e.trans_le h)
  exact extend (Function.invFun g) (Function.leftInverse_invFun g.injective).surjective f

def price (v : Cardinal.{u}) : Arrow → Cardinal.{u}
  | .ordinary => 1
  | .valency => v
  | .forest => 1

def OrdinaryValues (r v : Cardinal.{u}) : Prop :=
  number .ordinary r = 1 ∧ number .forest r = 1 ∧ number .valency r = v

/-- An equivalence inside ordinary mathematics, with no forcing premises. -/
theorem ordinary_values_iff {r v : Cardinal.{u}} (hr : 0 < r) (hv : 0 < v) :
    OrdinaryValues r v ↔
      ∀ (m : Arrow) (J : Type u), RosterCovers m r J ↔ price v m ≤ #J := by
  have pos (m : Arrow) : 0 < price v m := by cases m <;> first | exact hv | exact zero_lt_one
  constructor
  · intro h m
    have e : number m r = price v m := by
      cases m
      · exact h.1
      · exact h.2.2
      · exact h.2.1
    rw [number_roster hr] at e
    refine threshold (F := RosterCovers m r) (pos m) ?_ ?_ e
    · rintro I J π hπ ⟨H,b,d⟩
      refine ⟨H ∘ π,fun j => b (π j),fun A hA => ?_⟩
      obtain ⟨i,hi⟩ := d A hA
      obtain ⟨j,rfl⟩ := hπ i
      exact ⟨j,hi⟩
    · refine ⟨{A : SimpleGraph (Roster r) // Allowed m r A},Subtype.val,
        fun j => j.property,fun A a => ⟨⟨A,a⟩,SimpleGraph.Embedding.refl,?_,?_⟩⟩
      · exact fun _ _ => rfl
      · exact fun _ _ _ => rfl
  · intro h
    have e (m : Arrow) : number m r = price v m := by
      rw [number_roster hr]
      let T := {k | ∃ J : Type u, #J = k ∧ RosterCovers m r J}
      have b : price v m ∈ T :=
        ⟨(price v m).ord.ToType,mk_ord_toType _,(h m _).mpr (mk_ord_toType _).ge⟩
      refine (csInf_le' b).antisymm (le_csInf ⟨_,b⟩ ?_)
      rintro _ ⟨J,rfl,j⟩
      exact (h m J).mp j
    exact ⟨e .ordinary,e .forest,e .valency⟩
end

section
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name EastonBV.SetFormula
open SparseSpectrum MixedNames
open scoped Classical
variable {B : Type u} [CompleteBooleanAlgebra B] {r t κ : Cardinal.{u}}

/-- A total enumeration on the smaller ordinal is already a forbidden
partial enumeration for the larger budget, on the very same event. -/
theorem power_excludes (a : Ordinal.{u}) (lt : r < t) :
    Disjoint (powerExactTruth a r : B) (powerExactTruth a t) := by
  have inc : (powerExactTruth a r : B) ≤ smallerRosterTruth (powerName a) t := by
    refine inf_le_left.trans (le_iSup_of_le (check (ordPreset r.ord)) (le_inf ?_ ?_))
    · rw [check_mem_exact,ite_eq_left (ordPreset_mem_of_lt (ord_lt_ord.mpr lt))]
      exact le_top
    · exact iSup_le fun G => le_iSup_of_le G inf_le_left
  exact disjoint_compl_right.mono inc inf_le_right

theorem power_sign (a : Ordinal.{u}) (h : (powerExactTruth a r : B) = ⊤)
    (b : Cardinal.{u}) : (powerExactTruth a b : B) = if b = r then ⊤ else ⊥ := by
  split
  next e => exact e.symm ▸ h
  next e =>
    have d : Disjoint (powerExactTruth a r : B) (powerExactTruth a b) := by
      rcases lt_or_gt_of_ne e with hb|hb
      · exact (power_excludes a hb).symm
      · exact power_excludes a hb
    rwa [disjoint_iff,h,top_inf_eq] at d

def continuum (A : GroundScale κ 0) (a : Cardinal.{u}) : Cardinal.{u} :=
  if a ∈ range A.ν then succ (succ a) else succ a

def Signed (P : Type u) [Preorder P] (a b : Cardinal.{u}) :=
  ∀ z : Cardinal.{u}, (powerExactTruth a.ord z : PosetRO P) = if z = b then ⊤ else ⊥

theorem away_from_fixed {α : Ordinal.{u}} (e : ℵ_ α = κ)
    (small : α.card + ℵ₀ < κ) : ℵ_ κ.ord ≠ κ := by
  have h : α < κ.ord := lt_ord.mpr ((self_le_add_right _ _).trans_lt small)
  exact ((aleph_lt_aleph.mpr h).trans_eq' e).ne'

theorem schedule (A : GroundScale κ 0) (h : κ.IsSingular) :
    continuum A κ = succ κ ∧
    (∀ r < κ, continuum A r < κ) ∧
    ∀ b < κ, ∃ r, b < r ∧ r < κ ∧ ℵ₀ ≤ r ∧ continuum A r = succ (succ r) := by
  refine ⟨ite_eq_right (fun ⟨i,e⟩ => (A.below i).ne e),?_,?_⟩
  · intro r hr
    unfold continuum
    split
    · exact h.isSuccLimit.succ_lt (h.isSuccLimit.succ_lt hr)
    · exact h.isSuccLimit.succ_lt hr
  · intro b hb
    obtain ⟨i,hi⟩ := A.cofinal b hb
    exact ⟨A.ν i,hi,A.below i,(A.regular i).aleph0_le,ite_eq_left (mem_range_self i)⟩

/-- The nominal scale is common even when the two existential witnesses
of the scale-producing theorem are returned separately. -/
theorem scale_ext {A D : GroundScale κ 0} (e : A.ν = D.ν) : A = D := by
  cases A
  cases D
  cases e
  rfl
end

section
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum MixedBV
open scoped Classical
variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
  {d : ∀ i, Factor (A.ν i)} {P : Type u} [Preorder P]

/-- The same three admission tests as on the ordinary side, on a given
Boolean event. Each guest and embedding may be an arbitrary W-name on
the checked ordinal vertex roster. J is a ground index type. -/
def At (l : Levels κ) (c : PosetRO P) : Arrow → Type u → Prop
  | .ordinary, J => NamedOrdCover l J c
  | .valency, J => NamedValCover l J c
  | .forest, J => Wood.Cover l J c

theorem reindex (l : Levels κ) (c : PosetRO P) (m : Arrow)
    {I J : Type u} (π : J → I) (onto : Function.Surjective π) (h : At l c m I) :
    At l c m J := by
  cases m <;> obtain ⟨Y,a,b⟩ := h <;>
    refine ⟨Y ∘ π,fun j => a (π j),?_⟩ <;>
    intro e X hx p hp he <;>
    obtain ⟨q,hq,i,E,hE⟩ := b e X hx p hp he <;>
    obtain ⟨j,rfl⟩ := onto i <;>
    exact ⟨q,hq,j,E,hE⟩

/-- All candidate continuum values on all infinite ground cardinals, with
false values assigned bottom on the actual regular open algebra. -/
theorem signs (h : PrintedDisplays A S d) (r : Cardinal.{u}) (hr : ℵ₀ ≤ r) :
    Signed (ProductOrder d) r (continuum A r) :=
  power_sign r.ord (h.infinite r hr).1

/-- The named witnesses and budgets belong to this single product. -/
structure Side (P : Type u) [Preorder P] (κ v : Cardinal.{u}) : Prop where
  inhabited : Nonempty P
  preservation : Preserved P
  cofinalities : Cofinalities P
  small : ∀ r < κ, ∃ b < κ, ExactPower P r b
  sch : ExactPower P κ (succ κ)
  ordinary : UniversalCapped P κ
  forest : ∀ l : Levels κ, Wood.OneForest P l
  values : ∀ l : Levels κ, ∀ c : PosetRO P, c ≠ ⊥ →
    namedOrdNumber l c = 1 ∧ Wood.number l c = 1 ∧ namedValNumber l c = v
  budgets : ∀ l : Levels κ, ∀ c : PosetRO P, c ≠ ⊥ →
    ∀ (m : Arrow) (J : Type u), At l c m J ↔ price v m ≤ #J

theorem side (hκ : κ.IsSingular) (hn : ℵ_ κ.ord ≠ κ)
    (h : PrintedDisplays A S d) (det : Details A S d) :
    Side (ProductOrder d) κ (if BadCofinal A S κ then succ κ else 1) := by
  let v := if BadCofinal A S κ then succ κ else 1
  have hv : 0 < v := by
    unfold v
    split
    · exact hκ.pos.trans (lt_succ _)
    · exact zero_lt_one
  obtain ⟨small,sch,univH,disp⟩ := h.singular κ hκ
  have forest (l : Levels κ) := ((det.forest κ hκ).2 l).2.1 hn
  have values (l : Levels κ) (c : PosetRO (ProductOrder d)) (hc : c ≠ ⊥) :
      namedOrdNumber l c = 1 ∧ Wood.number l c = 1 ∧ namedValNumber l c = v := by
    obtain ⟨ord,_,val,fo⟩ := disp l c hc
    refine ⟨ord,fo.trans (ite_eq_right hn),?_⟩
    simpa only [hn,false_or,sup_successors_iff,v] using val
  refine ⟨h.inhabited,h.preservation,det.cofinalities,small,sch,univH,forest,values,?_⟩
  intro l c hc m
  have hpos : 0 < price v m := by cases m <;> first | exact hv | exact zero_lt_one
  obtain ⟨ord,fo,val⟩ := values l c hc
  refine threshold (F := At l c m) hpos (reindex l c m) ?_ ?_
  · cases m with
    | ordinary =>
      obtain ⟨Y,hY,recv⟩ := univH.2 l
      refine ⟨PUnit.{u+1},fun _ => Y,fun _ => hY.restrict le_top,?_⟩
      intro e X hx p _ hp
      exact ⟨p,le_rfl,PUnit.unit,recv (condition p) X (hx.restrict hp)⟩
    | valency =>
      obtain ⟨I,_,a⟩ := ((det.roots κ hκ).2 l).1
      exact ⟨I,a.restrict le_top⟩
    | forest =>
      obtain ⟨_,_,_,_,cov⟩ := forest l
      exact ⟨ULift.{u} Unit,cov c⟩
  · cases m
    · exact ord
    · exact val
    · exact fo

theorem none_bad (A : GroundScale κ 0) (h : κ.IsSingular) : ¬BadCofinal A ∅ κ := by
  intro bad
  obtain ⟨_,hi,_⟩ := bad 0 h.pos
  exact hi

theorem all_bad (A : GroundScale κ 0) (h : κ.IsSingular) : BadCofinal A univ κ := by
  intro b hb
  obtain ⟨i,hi⟩ := A.cofinal b hb
  exact ⟨i,mem_univ i,hi.trans (lt_succ _),h.isSuccLimit.succ_lt (A.below i)⟩

/-- A true double successor at cofinally many common sites, and a false
successor there, in each product. -/
def CofinalFailure (κ : Cardinal.{u}) (P Q : Type u) [Preorder P] [Preorder Q] : Prop :=
  ∀ b < κ, ∃ r, b < r ∧ r < κ ∧ ℵ₀ ≤ r ∧
    ExactPower P r (succ (succ r)) ∧ ExactPower Q r (succ (succ r)) ∧
    (MixedNames.powerExactTruth r.ord (succ r) : PosetRO P) = ⊥ ∧
    (MixedNames.powerExactTruth r.ord (succ r) : PosetRO Q) = ⊥

theorem failures {Q : Type u} [Preorder Q] (h : κ.IsSingular) (A : GroundScale κ 0)
    (agree : ∀ r, ℵ₀ ≤ r → Signed P r (continuum A r) ∧ Signed Q r (continuum A r)) :
    CofinalFailure κ P Q := by
  intro b hb
  obtain ⟨r,hi,lo,inf,eq⟩ := (schedule A h).2.2 b hb
  obtain ⟨x,y⟩ := agree r inf
  rw [eq] at x y
  exact ⟨r,hi,lo,inf,(x _).trans (ite_eq_left rfl),(y _).trans (ite_eq_left rfl),
    (x _).trans (ite_eq_right (lt_succ _).ne),(y _).trans (ite_eq_right (lt_succ _).ne)⟩

/-- The actual continued and stopped products on the same scale.
The two graph witnesses strengthen the cardinal comparison on the two
sides: one fixed name versus a guest defeating every family of size ≤ κ. -/
theorem matched_products
    (gch : ∀ r : Cardinal.{u}, ℵ₀ ≤ r → (2 : Cardinal) ^ r = succ r)
    (hκ : κ.IsSingular) (α : Ordinal.{u}) (e : ℵ_ α = κ) (small : α.card + ℵ₀ < κ) :
    ∃ A : GroundScale κ 0, ∃ d₀ d₁ : ∀ i, Factor (A.ν i),
      OnSites A ∅ gch d₀ ∧ OnSites A univ gch d₁ ∧
      (∀ r, ℵ₀ ≤ r → Signed (ProductOrder d₀) r (continuum A r) ∧
        Signed (ProductOrder d₁) r (continuum A r)) ∧
      CofinalFailure κ (ProductOrder d₀) (ProductOrder d₁) ∧
      Side (ProductOrder d₀) κ 1 ∧ Side (ProductOrder d₁) κ (succ κ) ∧
      ∀ l : Levels κ,
        (∃ Y : Name (PosetRO (ProductOrder d₀)), ValReceiver l Y) ∧
        NamedValLower (ProductOrder d₁) l := by
  let A : GroundScale κ 0 := GroundScale.of_singular hκ hκ.pos
  have make (s : Set (Index κ)) :
      ∃ d : ∀ i, Factor (A.ν i), OnSites A s gch d ∧ PrintedDisplays A s d ∧ Details A s d := by
    obtain ⟨D,hD,d,sites,disp,det,_⟩ := uni_val_mixed gch hκ A.ν A.regular A.below A.cofinal
      (fun i _ => A.width i) A.spacing s
    have hd : D = A := scale_ext hD
    subst D
    exact ⟨d,sites,disp,det⟩
  obtain ⟨d₀,s₀,p₀,t₀⟩ := make ∅
  obtain ⟨d₁,s₁,p₁,t₁⟩ := make univ
  have hn := away_from_fixed e small
  have good := none_bad A hκ
  have bad := all_bad A hκ
  have left := side hκ hn p₀ t₀
  have right := side hκ hn p₁ t₁
  rw [ite_eq_right good] at left
  rw [ite_eq_left bad] at right
  have both (r : Cardinal.{u}) (hr : ℵ₀ ≤ r) := And.intro (signs p₀ r hr) (signs p₁ r hr)
  refine ⟨A,d₀,d₁,s₀,s₁,both,failures hκ A both,left,right,?_⟩
  intro l
  obtain ⟨_,_,_,_,_,_,_,_,_,_,one⟩ := t₀.bounded κ hκ hn good
  obtain ⟨Y,recv,_⟩ := (one l).1
  exact ⟨⟨Y,recv⟩,(((t₁.roots κ hκ).2 l).2.2.1 bad).1⟩
end

section
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum MixedBV
open scoped Classical
variable {κ v : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "B" => PosetRO P

def ordinalBudget (l : Levels κ) (m : Arrow) (x : Name B) : B :=
  ⨆ a : Ordinal.{u}, beq x (check (ordPreset a)) ⊓
    ⨆ c : B, ⨆ (_ : At l c m a.ToType), c

theorem Side.read (h : Side P κ v) (l : Levels κ) (m : Arrow) (x : Name B) :
    ordinalBudget l m x =
      (⨆ a : Ordinal.{u}, beq x (check (ordPreset a))) ⊓
        (mem x (check (ordPreset (price v m).ord)))ᶜ := by
  rw [ordinalBudget,iSup_inf_eq]
  apply iSup_congr
  intro a
  let t : Name B := check (ordPreset a)
  let k : Name B := check (ordPreset (price v m).ord)
  have cost : price v m ≤ #a.ToType ↔ (price v m).ord ≤ a := by
    rw [mk_toType,ord_le]
  rcases lt_or_ge a (price v m).ord with small|big
  · have no : (⨆ c : B, ⨆ (_ : At l c m a.ToType), c) = ⊥ := by
      apply bot_unique
      refine iSup_le fun c => iSup_le fun hc => ?_
      by_cases he : c = ⊥
      · exact he.le
      exact (small.not_ge (cost.mp ((h.budgets l c he m _).mp hc))).elim
    have hit : beq x t ≤ mem x k := by
      have yes : mem t k = ⊤ :=
        (check_mem_exact _ _).trans (ite_eq_left (ordPreset_mem_of_lt small))
      have b := mem_congr_item t x k
      rwa [beq_symm t x,yes,inf_top_eq] at b
    rw [no,inf_bot_eq]
    exact (disjoint_iff.mp (disjoint_compl_right.mono hit le_rfl)).symm
  · have yes : (⨆ c : B, ⨆ (_ : At l c m a.ToType), c) = ⊤ := by
      apply top_unique
      refine le_iSup_of_le ⊤ ?_
      obtain ⟨p⟩ := h.inhabited
      have ne : (⊤ : B) ≠ ⊥ := fun e =>
        roSet_bot p ((condition_le_iff p ⊥).mp (le_top.trans_eq e))
      exact le_iSup_of_le ((h.budgets l _ ne m _).mpr (cost.mpr big)) le_rfl
    have miss : mem t k = ⊥ := (check_mem_exact _ _).trans
      (ite_eq_right (fun hmem => big.not_gt (ordPreset_mem_exact.mp hmem)))
    have avoid : beq x t ≤ (mem x k)ᶜ :=
      le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr
        (bot_unique ((mem_congr_item x t k).trans_eq miss)))
    rw [yes,inf_top_eq]
    exact (inf_eq_left.mpr avoid).symm
end

end IU1712
end
