import IUPrintedActualMiddleInfrastructureStock
universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 2500000

/-- Distinct physical path sites can be tested after different fixed
tree homeomorphisms. Shared owners are purposely not separated here. -/
theorem printedPathBank_genericDistinct_afterFixedWarps {I : Type u} {Sites : Type v}
    [Countable Sites] {α : Type w} [TopologicalSpace α] [T2Space α] [Nontrivial α]
    (owner : Sites→I) (warp : Sites→(ℕ→α) ≃ₜ (ℕ→α)) :
    {d : I→ℕ→α |
      ∀ s t, owner s≠owner t → warp s (d (owner s))≠warp t (d (owner t))}∈residual _ := by
  have loc (s t : Sites) (hne : owner s≠owner t) :
      {d : I→ℕ→α | warp s (d (owner s))≠warp t (d (owner t))}∈residual _ := by
    apply residual_of_dense_open
    · exact (isClosed_eq ((warp s).continuous.comp (continuous_apply (owner s)))
        ((warp t).continuous.comp (continuous_apply (owner t)))).isOpen_compl
    · rw [dense_iff_inter_open]
      rintro O hO ⟨d,hd⟩
      by_cases he : warp s (d (owner s))=warp t (d (owner t))
      · have h := hO.mem_nhds hd
        rw [nhds_pi,Filter.mem_pi'] at h
        obtain ⟨K,V,hV,hKO⟩ := h
        obtain ⟨u,hu,hu'⟩ := printedPathFiber_fresh_in_neighborhood (d (owner t)) (hV (owner t))
        let y := Function.update d (owner t) u
        refine ⟨y,hKO ?_,?_⟩
        · intro i hi
          by_cases hh : i=owner t
          · subst i
            simpa only [y,Function.update_self] using hu
          · simpa only [y,Function.update_of_ne hh] using mem_of_mem_nhds (hV i)
        · change warp s (Function.update d (owner t) u (owner s))≠
            warp t (Function.update d (owner t) u (owner t))
          rw [Function.update_of_ne hne,Function.update_self,he]
          exact fun H=>hu' ((warp t).injective H).symm
      · exact ⟨d,hd,he⟩
  apply eventually_countable_forall.mpr
  intro s
  apply eventually_countable_forall.mpr
  intro t
  by_cases hne : owner s≠owner t
  · exact Filter.mem_of_superset (loc s t hne) (fun _ h _=>h)
  · exact Eventually.of_forall (fun _ h=>False.elim (hne h))

/-- Register exactly the original dependent-product coordinates of a
finite set of bottom owners. No assumptions on the other fibre types. -/
def printedBottomSelected {J : Type u} (B : Set J) (F : Finset B) : Set J :=
  Subtype.val '' (F:Set B)

def printedBottomOwner {I : Type v} {J : Type u} {B : Set J}
    (e : B↪I) (F : Finset B) : printedBottomSelected B F↪I where
  toFun j := e ⟨j.val,by obtain ⟨k,_,hk⟩ := j.prop;exact hk ▸ k.prop⟩
  inj' := by
    intro j k h
    exact Subtype.ext (congrArg (fun x : B=>x.val) (e.injective h))

def printedBottomRestriction {I : Type v} {J : Type u} {X : Type w}
    {A : J→Type*} [TopologicalSpace X] [∀ j,TopologicalSpace (A j)]
    {B : Set J} (fibre : ∀ j : B,A j.1 ≃ₜ X)
    (e : B↪I) (F : Finset B) (d : I→X) :
    selectedPayloads A (printedBottomSelected B F) :=
  fun j => (fibre ⟨j.val,by obtain ⟨k,_,hk⟩ := j.prop;exact hk ▸ k.prop⟩).symm
    (d (printedBottomOwner e F j))

theorem printedBottomSections_generic_for_every_finite_selection
    {I : Type v} {J : Type u} [Countable J] {X : Type w}
    [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    {A : J→Type*} [∀ j,TopologicalSpace (A j)] [∀ j,PolishSpace (A j)]
    {B : Set J} (fibre : ∀ j : B,A j.1 ≃ₜ X) (e : B↪I)
    (O : ℕ→Set (∀ j,A j)) (hO : ∀ n,IsOpen (O n)) (hD : ∀ n,Dense (O n)) :
    {d : I→X | ∀ (F : Finset B) n,
      IsOpen {y | (payloadSplit A (printedBottomSelected B F)).symm
        (printedBottomRestriction fibre e F d,y)∈O n} ∧
      Dense {y | (payloadSplit A (printedBottomSelected B F)).symm
        (printedBottomRestriction fibre e F d,y)∈O n}}∈residual (I→X) := by
  apply eventually_countable_forall.mpr
  intro F
  let Q := printedBottomSelected B F
  let selectedHomeo : selectedPayloads A Q ≃ₜ (Q→X) :=
    Homeomorph.piCongrRight (fun j : Q=>fibre ⟨j.val,by obtain ⟨k,_,hk⟩ := j.prop;exact hk ▸ k.prop⟩)
  let W : Set (selectedPayloads A Q) := {x | ∀ n,
    IsOpen {y | (payloadSplit A Q).symm (x,y)∈O n} ∧
    Dense {y | (payloadSplit A Q).symm (x,y)∈O n}}
  have hW : W∈residual (selectedPayloads A Q) := simultaneous_payload_sections A Q O hO hD
  have hi : IsOpenQuotientMap (selectedHomeo.symm : (Q→X) → selectedPayloads A Q) :=
    ⟨selectedHomeo.symm.surjective,selectedHomeo.symm.continuous,selectedHomeo.symm.isOpenMap⟩
  have hW' := residual_preimage_of_openQuotientMap hi hW
  have hd := residual_preimage_of_openQuotientMap
    (printedCoordinateRestriction_open (printedBottomOwner e F)) hW'
  exact hd

#print axioms printedBottomSections_generic_for_every_finite_selection

section IndependentPhysicalProduct
variable {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u})

/-- One coordinate per raw vertex: common prefix, or one of the
two independently specified tail sides. A whole path is one field. -/
abbrev PrintedIndependentSite :=
  ({r : Rank a // r.1<k}×ℕ) ⊕ (Bool×({r : Rank a // ¬r.1<k}×ℕ))

def PrintedIndependentSite.rank (s : PrintedIndependentSite (a:=a) k) : Rank a :=
  match s with
  | .inl (r,_) => r.val
  | .inr (_,(r,_)) => r.val

def PrintedIndependentSite.side (s : PrintedIndependentSite (a:=a) k) : Bool :=
  match s with
  | .inl _ => false
  | .inr (b,_) => b

def PrintedIndependentSite.slot (s : PrintedIndependentSite (a:=a) k) : ℕ :=
  match s with
  | .inl (_,i) => i
  | .inr (_,(_,i)) => i

abbrev PrintedIndependentSite.Fibre (s : PrintedIndependentSite (a:=a) k) :=
  (D.shape (s.rank k)).Entry

instance (s : PrintedIndependentSite (a:=a) k) :
    PolishSpace (s.Fibre D k) := shapeEntryPolish _

def printedIndependentFields :
    IndependentPairData D k ≃ₜ (∀ s : PrintedIndependentSite (a:=a) k,s.Fibre D k) where
  toFun x s := match s with
    | .inl (r,i) => x.1 r i
    | .inr (false,(r,i)) => x.2.1 r i
    | .inr (true,(r,i)) => x.2.2 r i
  invFun f :=
    (fun r i=>f (.inl (r,i)),fun r i=>f (.inr (false,(r,i))),fun r i=>f (.inr (true,(r,i))))
  left_inv x := by rcases x with ⟨x,y,z⟩;rfl
  right_inv f := by
    funext s
    rcases s with ⟨q,i⟩ | ⟨b,q,i⟩
    · rfl
    · cases b <;> rfl
  continuous_toFun := by
    apply continuous_pi
    intro s
    rcases s with ⟨q,i⟩ | ⟨b,q,i⟩
    · exact (continuous_apply i).comp ((continuous_apply q).comp continuous_fst)
    · cases b
      · exact (continuous_apply i).comp ((continuous_apply q).comp
          (continuous_fst.comp continuous_snd))
      · exact (continuous_apply i).comp ((continuous_apply q).comp
          (continuous_snd.comp continuous_snd))
  continuous_invFun :=
    (continuous_pi fun r=>continuous_pi fun i=>continuous_apply (Sum.inl (r,i))).prodMk
      ((continuous_pi fun r=>continuous_pi fun i=>continuous_apply (Sum.inr (false,(r,i)))).prodMk
        (continuous_pi fun r=>continuous_pi fun i=>continuous_apply (Sum.inr (true,(r,i)))))
end IndependentPhysicalProduct
#print axioms printedIndependentFields

section IndependentSiteReadout
variable {a : Ordinal.{u}} (k : Ordinal.{u})

theorem PrintedIndependentSite.fields_injective (s t : PrintedIndependentSite (a:=a) k)
    (hr : s.rank k=t.rank k) (hs : s.side k=t.side k) (hi : s.slot k=t.slot k) : s=t := by
  rcases s with ⟨r,i⟩ | ⟨b,r,i⟩
  · rcases t with ⟨q,j⟩ | ⟨c,q,j⟩
    · have e : r=q := Subtype.ext hr
      change i=j at hi
      subst q
      subst j
      rfl
    · exfalso
      exact q.prop ((congrArg Subtype.val hr) ▸ r.prop)
  · rcases t with ⟨q,j⟩ | ⟨c,q,j⟩
    · exfalso
      exact r.prop ((congrArg Subtype.val hr).symm ▸ q.prop)
    · have e : r=q := Subtype.ext hr
      change b=c at hs
      change i=j at hi
      subst q
      subst c
      subst j
      rfl

theorem PrintedIndependentSite.not_lt_of_right (s : PrintedIndependentSite (a:=a) k)
    (h : s.side k=true) : ¬(s.rank k).1<k := by
  rcases s with ⟨r,i⟩ | ⟨b,r,i⟩
  · cases h
  · exact r.prop

def shapeBaseFibreHomeo {r : Rank a} (s : Shape r) (h : r.1=0) :
    s.Entry ≃ₜ PrintedCantor := by
  have he := shape_at_base s h
  subst s
  exact Homeomorph.refl _
end IndependentSiteReadout

theorem printedIndependentFields_read_side {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u})
    (x : IndependentPairData D k) (j : PrintedIndependentSite (a:=a) k) :
    printedIndependentFields D k x j =
      (if j.side k then IndependentPairData.right x else IndependentPairData.left x)
        (j.rank k) (j.slot k) := by
  rcases j with ⟨r,i⟩ | ⟨b,r,i⟩
  · simp [printedIndependentFields,PrintedIndependentSite.side,PrintedIndependentSite.rank,
      PrintedIndependentSite.slot,IndependentPairData.left,rawPrefixSuffix,payloadSplit,r.prop]
    rfl
  · cases b <;> simp [printedIndependentFields,PrintedIndependentSite.side,PrintedIndependentSite.rank,
      PrintedIndependentSite.slot,IndependentPairData.left,IndependentPairData.right,
      rawPrefixSuffix,payloadSplit,r.prop] <;> rfl

theorem shapeBaseFibreHomeo_symm_heq {a : Ordinal.{u}} {r : Rank a} (s : Shape r)
    (h : r.1=0) (x : PrintedCantor) :
    HEq ((shapeBaseFibreHomeo s h).symm x) x := by
  have e := shape_at_base s h
  subst s
  rfl

theorem shapeBaseFibreHomeo_symm_cast {a : Ordinal.{u}} {r : Rank a} (s : Shape r)
    (h : r.1=0) (x : PrintedCantor) :
    (shapeBaseFibreHomeo s h).symm x=Eq.mp (congrArg Shape.Entry (shape_at_base s h).symm) x := by
  have e := shape_at_base s h
  subst s
  rfl


namespace CommonMiddleWindow
section ExactNonbitCoordinates
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)

def actualBottomRank (k : Rank a) : Rank a := ⟨0,(show (0 : Ordinal.{u}) ≤ k.1 from zero_le).trans_lt k.2⟩

def actualVertexOwnerAt (r : Rank a) (s : VertexSite) : U.VertexQuotient S k r :=
  Quot.mk (U.vertexSiteStep S k r) s

abbrev AdjacentExactCoordinate (l : Bool) := range ((U.endpointPair l).occurrenceOwner S k)

def adjacentBottomOwners (l : Bool) : Set (U.AdjacentExactCoordinate S k l) :=
  {c | ∃ z,c.val=.base (actualBottomRank k) z}

theorem adjacentBottom_existsSite (l : Bool) (c : U.adjacentBottomOwners S k l) :
    ∃ t : Bool×ℕ,(U.endpointPair l).chartKey S k (.base t.1 (actualBottomRank k) rfl t.2)=c.val := by
  obtain ⟨oc,he⟩ := c.val.prop
  obtain ⟨z,hz⟩ := c.prop
  have e := he.trans hz
  cases oc with
  | base s r hr i =>
    have eq : r=actualBottomRank k := (PrintedPairOwner.base.inj e).1
    subst r
    exact ⟨(s,i),Subtype.ext he⟩
  | path => cases e
  | bit => cases e

def adjacentBottomSite (l : Bool) (c : U.adjacentBottomOwners S k l) : Bool×ℕ :=
  (U.adjacentBottom_existsSite S k l c).choose

theorem adjacentBottomSite_chartKey (l : Bool) (c : U.adjacentBottomOwners S k l) :
    (U.endpointPair l).chartKey S k (.base (U.adjacentBottomSite S k l c).1 (actualBottomRank k)
      rfl (U.adjacentBottomSite S k l c).2)=c.val :=
  (U.adjacentBottom_existsSite S k l c).choose_spec

def adjacentBottomEmbedding (l : Bool) :
    U.adjacentBottomOwners S k l ↪ U.VertexQuotient S k (actualBottomRank k) where
  toFun c := U.actualVertexOwnerAt S k (actualBottomRank k)
    (l,(U.adjacentBottomSite S k l c).1,(U.adjacentBottomSite S k l c).2)
  inj' := by
    intro c d he
    have h := U.vertexQuotient_reflectsLocalOwners S k (actualBottomRank k) l _ _ _ _ he
    apply Subtype.ext
    rw [← U.adjacentBottomSite_chartKey S k l c,← U.adjacentBottomSite_chartKey S k l d]
    apply Subtype.ext
    exact congrArg (PrintedPairOwner.base (actualBottomRank k)) h

def ownerBaseFibreHomeo (r : Rank a) (j : PrintedPairOwner a) (v : PrintedVertexOwner)
    (h : j=.base r v) : j.Fibre ≃ₜ PrintedCantor := by
  subst j
  exact Homeomorph.refl _

theorem ownerBaseFibreHomeo_symm_heq (r : Rank a) (j : PrintedPairOwner a)
    (v : PrintedVertexOwner) (h : j=.base r v) (x : PrintedCantor) :
    HEq ((ownerBaseFibreHomeo r j v h).symm x) x := by
  subst j
  rfl

def adjacentBottomFibre (l : Bool) (c : U.adjacentBottomOwners S k l) :
    c.val.val.Fibre ≃ₜ PrintedCantor :=
  ownerBaseFibreHomeo (actualBottomRank k) _ (show ∃ z,c.val.val=.base (actualBottomRank k) z from c.prop).choose
    (show ∃ z,c.val.val=.base (actualBottomRank k) z from c.prop).choose_spec

def independentBottomOwners : Set (PrintedIndependentSite (a:=a) k.1) :=
  {v | v.rank k.1=actualBottomRank k}

def independentBottomFibre (s : independentBottomOwners k) :
    s.val.Fibre (printedDiagramSpec S) k.1 ≃ₜ PrintedCantor :=
  shapeBaseFibreHomeo _ (congrArg Subtype.val s.prop)

def independentBottomEmbedding (gap : PrintedWidthTwo (L:=L) a) :
    independentBottomOwners k ↪ U.VertexQuotient S k (actualBottomRank k) where
  toFun c := U.actualVertexOwnerAt S k (actualBottomRank k)
    (c.val.side k.1,c.val.side k.1,c.val.slot k.1)
  inj' := by
    intro c d h
    apply Subtype.ext
    have hSide : c.val.side k.1=d.val.side k.1 := by
      by_contra ne
      have hK : k=actualBottomRank k := by
        apply Subtype.ext
        change k.1=0
        have hNo : ¬(actualBottomRank k).1<k.1 := by
          cases hc : c.val.side k.1 <;> cases hd : d.val.side k.1
          · exact (ne (hc.trans hd.symm)).elim
          · exact d.prop ▸ (d.val.not_lt_of_right k.1 hd)
          · exact c.prop ▸ (c.val.not_lt_of_right k.1 hc)
          · exact (ne (hc.trans hd.symm)).elim
        exact le_antisymm (le_of_not_gt hNo) zero_le
      have hab (i j : ℕ) : U.actualVertexOwnerAt S k (actualBottomRank k) (false,false,i) ≠
          U.actualVertexOwnerAt S k (actualBottomRank k) (true,true,j) := by
        have aux (r : Rank a) (e : r=k) : U.actualVertexOwnerAt S k r (false,false,i) ≠
            U.actualVertexOwnerAt S k r (true,true,j) := by
          subst r
          exact U.vertexQuotient_independent_endpoints_at S gap k i j
        exact aux _ hK.symm
      cases hc : c.val.side k.1 <;> cases hd : d.val.side k.1
      · exact ne (hc.trans hd.symm)
      · exact hab _ _ (by simpa only [hc,hd] using h)
      · exact hab _ _ (by simpa only [hc,hd] using h.symm)
      · exact ne (hc.trans hd.symm)
    have h' := U.vertexQuotient_reflectsLocalOwners S k (actualBottomRank k) (c.val.side k.1)
      (c.val.side k.1) (c.val.side k.1) (c.val.slot k.1) (d.val.slot k.1)
      (by simpa only [actualVertexOwnerAt,←hSide] using h)
    exact c.val.fields_injective k.1 d.val (c.prop.trans d.prop.symm) hSide
      ((U.endpointPair _).vertexOwner_injectiveOnSide S k (actualBottomRank k) _ h')

end ExactNonbitCoordinates
end CommonMiddleWindow

namespace CommonMiddleWindow
section CompatiblePathBank
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)

theorem countableActualVertexOwners (r : Rank a) : Countable (U.VertexQuotient S k r) := by
  apply Function.Surjective.countable (f:=U.actualVertexOwnerAt S k r)
  intro t
  refine Quot.inductionOn t ?_
  exact fun v=>⟨v,rfl⟩

def actualSitePathWarp (r : Rank a) (h : IsSuccLimit r.1) (s : VertexSite) :
    (ℕ→ℕ) ≃ₜ (ℕ→ℕ) :=
  if s.1 && !s.2.1 then
    (U.switchWholeTower S k).paths r h (scheduleLadder L r h) (S.words r)
      (scheduleShape_limit S r h)
  else Homeomorph.refl _

def ActualPathBankDistinct (P : U.GlobalPaths S k) : Prop :=
  ∀ (r : Rank a) (h : IsSuccLimit r.1) (s t : VertexSite),
    U.actualVertexOwnerAt S k r s≠U.actualVertexOwnerAt S k r t →
      U.actualSitePathWarp S k r h s (P r h (U.actualVertexOwnerAt S k r s))≠
      U.actualSitePathWarp S k r h t (P r h (U.actualVertexOwnerAt S k r t))

theorem existsActualPathBankDistinct : ∃ P : U.GlobalPaths S k, U.ActualPathBankDistinct S k P := by
  have H (r : Rank a) (h : IsSuccLimit r.1) : ∃ d : U.VertexQuotient S k r→ℕ→ℕ,
      ∀ (s t : VertexSite),U.actualVertexOwnerAt S k r s≠U.actualVertexOwnerAt S k r t →
        U.actualSitePathWarp S k r h s (d (U.actualVertexOwnerAt S k r s))≠
        U.actualSitePathWarp S k r h t (d (U.actualVertexOwnerAt S k r t)) := by
    letI := U.countableActualVertexOwners S k r
    letI : Nonempty (U.VertexQuotient S k r→ℕ→ℕ) := ⟨fun _ _=>0⟩
    obtain ⟨G,gSub,_,gDense⟩ := mem_residual.mp
      (printedPathBank_genericDistinct_afterFixedWarps (U.actualVertexOwnerAt S k r)
        (U.actualSitePathWarp S k r h))
    exact gDense.nonempty.mono gSub
  choose d hd using H
  exact ⟨d,hd⟩

theorem GlobalDiagramFields.pathDistinct_of_globalBank
    {B : U.GlobalDiagramFields S k} (h : U.ActualPathBankDistinct S k B.paths)
    (r : Rank a) (hr : IsSuccLimit r.1) (l b l' b' : Bool) (i j : ℕ)
    (hne : U.actualVertexOwnerAt S k r (l,b,i)≠U.actualVertexOwnerAt S k r (l',b',j)) :
    B.rawPath r hr l b i≠B.rawPath r hr l' b' j := by
  by_cases h₁ : (l && !b)=true <;> by_cases h₂ : (l' && !b')=true <;>
    simpa [GlobalDiagramFields.rawPath,actualSitePathWarp,actualVertexOwnerAt,h₁,h₂] using
      h r hr (l,b,i) (l',b',j) hne

def actualLiftBottomBank (d : U.VertexQuotient S k (actualBottomRank k)→PrintedCantor) :
    U.GlobalPayloads S k := fun _r hr s=>
  d (Eq.mp (congrArg (U.VertexQuotient S k) (Subtype.ext hr)) s)

theorem actualLiftBottomBank_read (d : U.VertexQuotient S k (actualBottomRank k)→PrintedCantor)
    (s : U.VertexQuotient S k (actualBottomRank k)) :
    U.actualLiftBottomBank S k d (actualBottomRank k) rfl s=d s := rfl

end CompatiblePathBank
end CommonMiddleWindow
#print axioms CommonMiddleWindow.existsActualPathBankDistinct
#print axioms CommonMiddleWindow.GlobalDiagramFields.pathDistinct_of_globalBank

namespace CommonMiddleWindow
section ThreeViewBottomSections
set_option maxHeartbeats 210000
set_option synthInstance.maxHeartbeats 4500
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)
    (gap : PrintedWidthTwo (L:=L) a)

structure ThreeViewBottomTests where
  adjacent : ∀ l : Bool,ℕ→Set ((U.endpointPair l).ExactPairChart S k)
  endpoint : ℕ→Set (IndependentPairData (printedDiagramSpec S) k.1)
  adjacentOpen : ∀ l n,IsOpen (adjacent l n)
  adjacentDense : ∀ l n,Dense (adjacent l n)
  endpointOpen : ∀ n,IsOpen (endpoint n)
  endpointDense : ∀ n,Dense (endpoint n)

def ThreeViewBottomTests.endpointFields (T : U.ThreeViewBottomTests S k) (n : ℕ) :
    Set (∀ s : PrintedIndependentSite (a:=a) k.1,s.Fibre (printedDiagramSpec S) k.1) :=
  (printedIndependentFields (printedDiagramSpec S) k.1).symm ⁻¹' T.endpoint n

def printsDenseSection {J : Type u} (A : J→Type*) [∀ j,TopologicalSpace (A j)]
    (Q : Set J) (f : selectedPayloads A Q) (O : Set (∀ j,A j)) : Prop :=
  IsOpen {y | (payloadSplit A Q).symm (f,y)∈O} ∧
    Dense {y | (payloadSplit A Q).symm (f,y)∈O}


abbrev ActualBottomBank := U.VertexQuotient S k (actualBottomRank k)→PrintedCantor

def ThreeViewBottomTests.adjacentSections (T : U.ThreeViewBottomTests S k)
    (l : Bool) (d : U.ActualBottomBank S k) : Prop :=
  ∀ (F : Finset (U.adjacentBottomOwners S k l)) n,
    printsDenseSection (fun c : U.AdjacentExactCoordinate S k l=>c.val.Fibre)
      (printedBottomSelected (U.adjacentBottomOwners S k l) F)
      (printedBottomRestriction (U.adjacentBottomFibre S k l)
        (U.adjacentBottomEmbedding S k l) F d) (T.adjacent l n)

def ThreeViewBottomTests.independentSections (T : U.ThreeViewBottomTests S k)
    (d : U.ActualBottomBank S k) : Prop :=
  ∀ (F : Finset (independentBottomOwners k)) n,
    printsDenseSection (fun c : PrintedIndependentSite k.1=>c.Fibre (printedDiagramSpec S) k.1)
      (printedBottomSelected (independentBottomOwners k) F)
      (printedBottomRestriction (independentBottomFibre S k) (U.independentBottomEmbedding S k gap) F d)
        (T.endpointFields U S k n)

def ThreeViewBottomTests.admitsBank (T : U.ThreeViewBottomTests S k)
    (d : U.ActualBottomBank S k) : Prop :=
  (∀ l,T.adjacentSections U S k l d) ∧ T.independentSections U S k gap d

theorem ThreeViewBottomTests.adjacent_genericBanks [Countable (Rank a)]
    (T : U.ThreeViewBottomTests S k) (l : Bool) :
    {d | T.adjacentSections U S k l d}∈residual (U.ActualBottomBank S k) := by
  letI : PolishSpace PrintedCantor := shapeEntryPolish (.base (r:=actualBottomRank k) rfl)
  letI : Countable (PrintedPairOccurrence a) := printedPairOccurrence_countable
  letI : Countable (U.AdjacentExactCoordinate S k l) :=
    (Set.countable_range ((U.endpointPair l).occurrenceOwner S k)).to_subtype
  letI (c : U.AdjacentExactCoordinate S k l) : PolishSpace c.val.Fibre := c.val.fibrePolish
  exact printedBottomSections_generic_for_every_finite_selection (A:=fun c=>c.val.Fibre)
    (U.adjacentBottomFibre S k l) (U.adjacentBottomEmbedding S k l)
      (T.adjacent l) (T.adjacentOpen l) (T.adjacentDense l)

theorem ThreeViewBottomTests.independent_genericBanks [Countable (Rank a)]
    (T : U.ThreeViewBottomTests S k) :
    {d | T.independentSections U S k gap d}∈residual (U.ActualBottomBank S k) := by
  letI : PolishSpace PrintedCantor := shapeEntryPolish (.base (r:=actualBottomRank k) rfl)
  letI (j : PrintedIndependentSite (a:=a) k.1) :
      PolishSpace (j.Fibre (printedDiagramSpec S) k.1) := shapeEntryPolish _
  let E := printedIndependentFields (printedDiagramSpec S) k.1
  have hOpen (n : ℕ) : IsOpen (T.endpointFields U S k n) :=
    (T.endpointOpen n).preimage E.symm.continuous
  have hDense (n : ℕ) : Dense (T.endpointFields U S k n) :=
    (show IsOpenQuotientMap E.symm from ⟨E.symm.surjective,E.symm.continuous,E.symm.isOpenMap⟩).dense_preimage_iff.mpr
      (T.endpointDense n)
  exact printedBottomSections_generic_for_every_finite_selection
    (A:=fun c=>c.Fibre (printedDiagramSpec S) k.1)
    (independentBottomFibre S k) (U.independentBottomEmbedding S k gap)
      (T.endpointFields U S k) hOpen hDense

theorem ThreeViewBottomTests.admits_genericBanks [Countable (Rank a)]
    (T : U.ThreeViewBottomTests S k) :
    {d | T.admitsBank U S k gap d}∈residual (U.ActualBottomBank S k) := by
  have both : {d | ∀ l,T.adjacentSections U S k l d}∈residual (U.ActualBottomBank S k) :=
    eventually_countable_forall.mpr (T.adjacent_genericBanks U S k)
  exact inter_mem both (T.independent_genericBanks U S k gap)

structure ActualNonbitBank (T : U.ThreeViewBottomTests S k) where
  bottom : U.VertexQuotient S k (actualBottomRank k)→PrintedCantor
  bottomDistinct : Injective bottom
  bottomSections : T.admitsBank U S k gap bottom
  paths : U.GlobalPaths S k
  pathDistinct : U.ActualPathBankDistinct S k paths

theorem existsActualNonbitBank [Countable (Rank a)] (T : U.ThreeViewBottomTests S k) :
    Nonempty (U.ActualNonbitBank S k gap T) := by
  letI : PolishSpace PrintedCantor := shapeEntryPolish (.base (r:=actualBottomRank k) rfl)
  letI := U.countableActualVertexOwners S k (actualBottomRank k)
  letI : Nonempty (U.VertexQuotient S k (actualBottomRank k)→PrintedCantor) := ⟨fun _ _=>false⟩
  have hInj : {d : U.VertexQuotient S k (actualBottomRank k)→PrintedCantor | Injective d}∈residual _ :=
    printedPathBank_genericDistinct
  obtain ⟨G,hG,_,hD⟩ := mem_residual.mp (inter_mem hInj (T.admits_genericBanks U S k gap))
  obtain ⟨d,hd⟩ := hD.nonempty.mono hG
  obtain ⟨p,hp⟩ := U.existsActualPathBankDistinct S k
  exact ⟨⟨d,hd.1,hd.2,p,hp⟩⟩

def ActualNonbitBank.fields {T : U.ThreeViewBottomTests S k}
    (B : U.ActualNonbitBank S k gap T) (bits : U.GlobalBits S k) : U.GlobalDiagramFields S k :=
  ⟨bits,U.actualLiftBottomBank S k B.bottom,B.paths⟩

def ActualNonbitBank.amalgam {T : U.ThreeViewBottomTests S k}
    (B : U.ActualNonbitBank S k gap T) (bits : U.GlobalBits S k) : U.ActualAmalgam S k :=
  (B.fields U S k gap bits).actualAmalgam

end ThreeViewBottomSections
end CommonMiddleWindow
#print axioms CommonMiddleWindow.ThreeViewBottomTests.admits_genericBanks
#print axioms CommonMiddleWindow.existsActualNonbitBank

namespace CommonMiddleWindow
section ActualViewReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def actualAmalgamAdjacent (x : U.ActualAmalgam S k) :
    ∀ l : Bool,(U.endpointPair l).ExactPairChart S k
  | false=>x.val.1
  | true=>x.val.2

theorem GlobalDiagramFields.adjacent_chart_from_fields (A : U.GlobalDiagramFields S k) (l : Bool) :
    actualAmalgamAdjacent A.actualAmalgam l=
      (U.endpointPair l).chartFromCompatible S k (A.rawDiagram l) := by
  cases l <;> rfl

theorem GlobalDiagramFields.adjacent_bottom_at_site (A : U.GlobalDiagramFields S k)
    (l b : Bool) (i : ℕ) :
    actualAmalgamAdjacent A.actualAmalgam l
      ((U.endpointPair l).chartKey S k (.base b (actualBottomRank k) rfl i)) =
        A.payload (actualBottomRank k) rfl (U.actualVertexOwnerAt S k (actualBottomRank k) (l,b,i)) := by
  let r := actualBottomRank k
  let hc := shape_at_base ((printedDiagramSpec S).shape r) (show r.1=0 from rfl)
  rw [A.adjacent_chart_from_fields,(U.endpointPair l).chartFromCompatible_at S k _
    (A.compatibleLeg l),occurrenceReadRaw_base _ S k _ b r rfl i hc,
    A.cast_rawDiagram l b r i (.base rfl) hc]
  rfl

theorem GlobalDiagramFields.adjacent_bottom_actual (A : U.GlobalDiagramFields S k)
    (l : Bool) (c : U.adjacentBottomOwners S k l) :
    actualAmalgamAdjacent A.actualAmalgam l c.val =
      (U.adjacentBottomFibre S k l c).symm
        (A.payload (actualBottomRank k) rfl (U.adjacentBottomEmbedding S k l c)) := by
  let b := U.adjacentBottomSite S k l c
  let w := A.payload (actualBottomRank k) rfl (U.adjacentBottomEmbedding S k l c)
  have he := U.adjacentBottomSite_chartKey S k l c
  have h₁ : HEq (actualAmalgamAdjacent A.actualAmalgam l c.val) w := by
    have h := heq_of_eq (A.adjacent_bottom_at_site l b.1 b.2)
    unfold b at h
    change HEq (actualAmalgamAdjacent A.actualAmalgam l
      ((U.endpointPair l).chartKey S k
        (.base (U.adjacentBottomSite S k l c).1 (actualBottomRank k) rfl
          (U.adjacentBottomSite S k l c).2))) w at h
    rw [he] at h
    exact h
  have h₂ : HEq ((U.adjacentBottomFibre S k l c).symm w) w := by
    exact ownerBaseFibreHomeo_symm_heq (actualBottomRank k) _ _ _ w
  exact eq_of_heq (h₁.trans h₂.symm)

theorem GlobalDiagramFields.independent_fields_read_side (A : U.GlobalDiagramFields S k)
    (j : PrintedIndependentSite (a:=a) k.1) :
    printedIndependentFields (printedDiagramSpec S) k.1 (independentEndpointView A.actualAmalgam) j =
      A.rawDiagram (j.side k.1) (j.side k.1) (j.rank k.1) (j.slot k.1) := by
  rw [printedIndependentFields_read_side]
  cases hs : j.side k.1
  · simp only [Bool.false_eq_true,ite_false]
    rw [(independentEndpointView_reads A.actualAmalgam).1]
    change (U.leftPair.exactChartDiagram S k false (A.actualAmalgam).val.1) _ _=_
    rw [show (A.actualAmalgam).val.1=(U.leftPair.chartFromCompatible S k (A.rawDiagram false)) from rfl,
      U.leftPair.chartFromCompatible_reads S k _ (A.compatibleLeg false)]
  · simp only [ite_true]
    rw [(independentEndpointView_reads A.actualAmalgam).2]
    change (U.rightPair.exactChartDiagram S k true (A.actualAmalgam).val.2) _ _=_
    rw [show (A.actualAmalgam).val.2=(U.rightPair.chartFromCompatible S k (A.rawDiagram true)) from rfl,
      U.rightPair.chartFromCompatible_reads S k _ (A.compatibleLeg true)]

theorem GlobalDiagramFields.independent_bottom_actual (A : U.GlobalDiagramFields S k)
    (gap : PrintedWidthTwo (L:=L) a) (j : independentBottomOwners k) :
    printedIndependentFields (printedDiagramSpec S) k.1 (independentEndpointView A.actualAmalgam)
      j.val = (independentBottomFibre S k j).symm
        (A.payload (actualBottomRank k) rfl (U.independentBottomEmbedding S k gap j)) := by
  rw [A.independent_fields_read_side]
  let b := j.val.side k.1
  let i := j.val.slot k.1
  let w := A.payload (actualBottomRank k) rfl (U.independentBottomEmbedding S k gap j)
  have h₁ (r : Rank a) (e : r=actualBottomRank k) :
      HEq (A.rawDiagram b b r i) w := by
    subst r
    let hS := shape_at_base ((printedDiagramSpec S).shape (actualBottomRank k)) (show
      (actualBottomRank k).1=0 from rfl)
    have h := A.cast_rawDiagram b b (actualBottomRank k) i (.base rfl) hS
    change Eq.mp (congrArg Shape.Entry hS) (A.rawDiagram b b (actualBottomRank k) i)=w at h
    exact (cast_heq (congrArg Shape.Entry hS) (A.rawDiagram b b (actualBottomRank k) i)).symm.trans
      (heq_of_eq h)
  have h₂ : HEq ((independentBottomFibre S k j).symm w) w := by
    exact shapeBaseFibreHomeo_symm_heq _ (congrArg Subtype.val j.prop) w
  exact eq_of_heq ((h₁ (j.val.rank k.1) j.prop).trans h₂.symm)

end ActualViewReadback
end CommonMiddleWindow
#print axioms CommonMiddleWindow.GlobalDiagramFields.adjacent_bottom_actual
#print axioms CommonMiddleWindow.GlobalDiagramFields.independent_bottom_actual

namespace CommonMiddleWindow
section ExactNonbitUse
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a} {gap : PrintedWidthTwo (L:=L) a}
    {T : U.ThreeViewBottomTests S k}

theorem ActualNonbitBank.actual_adjacent_sections
    (B : U.ActualNonbitBank S k gap T) (bits : U.GlobalBits S k)
    (l : Bool) (F : Finset (U.adjacentBottomOwners S k l)) (n : ℕ) :
    printsDenseSection (fun c : U.AdjacentExactCoordinate S k l=>c.val.Fibre)
      (printedBottomSelected (U.adjacentBottomOwners S k l) F)
      (fun j=>actualAmalgamAdjacent (B.amalgam U S k gap bits) l j.val) (T.adjacent l n) := by
  let A := B.fields U S k gap bits
  have e : (fun j : printedBottomSelected (U.adjacentBottomOwners S k l) F=>
      actualAmalgamAdjacent (B.amalgam U S k gap bits) l j.val)=
      printedBottomRestriction (A:=fun c : U.AdjacentExactCoordinate S k l=>c.val.Fibre)
        (U.adjacentBottomFibre S k l) (U.adjacentBottomEmbedding S k l) F B.bottom := by
    funext j
    let c : U.adjacentBottomOwners S k l := ⟨j.val,by
      obtain ⟨p,_,hp⟩ := j.prop
      exact hp ▸ p.prop⟩
    have h := A.adjacent_bottom_actual l c
    change actualAmalgamAdjacent A.actualAmalgam l j.val =
      (U.adjacentBottomFibre S k l c).symm (B.bottom (U.adjacentBottomEmbedding S k l c))
    exact h
  rw [e]
  exact B.bottomSections.1 l F n

theorem ActualNonbitBank.actual_independent_sections
    (B : U.ActualNonbitBank S k gap T) (bits : U.GlobalBits S k)
    (F : Finset (independentBottomOwners k)) (n : ℕ) :
    printsDenseSection (fun c : PrintedIndependentSite k.1=>c.Fibre (printedDiagramSpec S) k.1)
      (printedBottomSelected (independentBottomOwners k) F)
      (fun j=>printedIndependentFields (printedDiagramSpec S) k.1
        (independentEndpointView (B.amalgam U S k gap bits)) j.val) (T.endpointFields U S k n) := by
  let A := B.fields U S k gap bits
  have e : (fun j : printedBottomSelected (independentBottomOwners k) F=>
      printedIndependentFields (printedDiagramSpec S) k.1
        (independentEndpointView (B.amalgam U S k gap bits)) j.val)=
      printedBottomRestriction (independentBottomFibre S k) (U.independentBottomEmbedding S k gap) F B.bottom := by
    funext j
    let c : independentBottomOwners k := ⟨j.val,by
      obtain ⟨p,_,hp⟩ := j.prop
      exact hp ▸ p.prop⟩
    have h := A.independent_bottom_actual gap c
    change printedIndependentFields (printedDiagramSpec S) k.1
      (independentEndpointView A.actualAmalgam) j.val =
        (independentBottomFibre S k c).symm (B.bottom (U.independentBottomEmbedding S k gap c))
    exact h
  rw [e]
  exact B.bottomSections.2 F n

theorem ActualNonbitBank.bottom_at_sitesDistinct
    (B : U.ActualNonbitBank S k gap T) (bits : U.GlobalBits S k)
    (l b l' b' : Bool) (i j : ℕ)
    (hne : U.actualVertexOwnerAt S k (actualBottomRank k) (l,b,i)≠
      U.actualVertexOwnerAt S k (actualBottomRank k) (l',b',j)) :
    actualAmalgamAdjacent (B.amalgam U S k gap bits) l
      ((U.endpointPair l).chartKey S k (.base b (actualBottomRank k) rfl i)) ≠
    actualAmalgamAdjacent (B.amalgam U S k gap bits) l'
      ((U.endpointPair l').chartKey S k (.base b' (actualBottomRank k) rfl j)) := by
  let A := B.fields U S k gap bits
  have he := A.adjacent_bottom_at_site l b i
  have he' := A.adjacent_bottom_at_site l' b' j
  change actualAmalgamAdjacent A.actualAmalgam l
    ((U.endpointPair l).chartKey S k (.base b (actualBottomRank k) rfl i)) ≠
      actualAmalgamAdjacent A.actualAmalgam l'
        ((U.endpointPair l').chartKey S k (.base b' (actualBottomRank k) rfl j))
  rw [he,he']
  change B.bottom _≠B.bottom _
  exact fun he=>hne (B.bottomDistinct he)

theorem ActualNonbitBank.path_at_sitesDistinct
    (B : U.ActualNonbitBank S k gap T) (bits : U.GlobalBits S k)
    (r : Rank a) (hr : IsSuccLimit r.1) (l b l' b' : Bool) (i j : ℕ)
    (hne : U.actualVertexOwnerAt S k r (l,b,i)≠U.actualVertexOwnerAt S k r (l',b',j)) :
    (B.fields U S k gap bits).rawPath r hr l b i≠
      (B.fields U S k gap bits).rawPath r hr l' b' j :=
    GlobalDiagramFields.pathDistinct_of_globalBank U S k (B:=B.fields U S k gap bits)
      B.pathDistinct r hr l b l' b' i j hne

end ExactNonbitUse
end CommonMiddleWindow
#print axioms CommonMiddleWindow.ActualNonbitBank.actual_adjacent_sections
#print axioms CommonMiddleWindow.ActualNonbitBank.actual_independent_sections
#print axioms CommonMiddleWindow.ActualNonbitBank.bottom_at_sitesDistinct
#print axioms CommonMiddleWindow.ActualNonbitBank.path_at_sitesDistinct

namespace CommonMiddleWindow
section PhysicalPathConsumer
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a} {gap : PrintedWidthTwo (L:=L) a}
    {T : U.ThreeViewBottomTests S k}

theorem GlobalDiagramFields.actualAmalgam_readField (A : U.GlobalDiagramFields S k)
    (l b : Bool) :
    (U.endpointPair l).exactChartDiagram S k b (actualAmalgamAdjacent A.actualAmalgam l) =
      A.rawDiagram l b := by
  rw [A.adjacent_chart_from_fields,
    (U.endpointPair l).chartFromCompatible_reads S k _ (A.compatibleLeg l)]

def actualAmalgamLimitRead (p : U.ActualAmalgam S k) (r : Rank a)
    (hr : IsSuccLimit r.1) (l b : Bool) (i : ℕ) : ℕ→ℕ :=
  Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr))
    ((U.endpointPair l).exactChartDiagram S k b (actualAmalgamAdjacent p l) r i)

theorem GlobalDiagramFields.actualAmalgam_readPath (A : U.GlobalDiagramFields S k)
    (r : Rank a) (hr : IsSuccLimit r.1) (l b : Bool) (i : ℕ) :
    actualAmalgamLimitRead A.actualAmalgam r hr l b i=A.rawPath r hr l b i := by
  unfold actualAmalgamLimitRead
  rw [A.actualAmalgam_readField,A.cast_rawDiagram l b r i _ (scheduleShape_limit S r hr)]
  rfl

theorem ActualNonbitBank.actual_path_at_sitesDistinct
    (B : U.ActualNonbitBank S k gap T) (bits : U.GlobalBits S k)
    (r : Rank a) (hr : IsSuccLimit r.1) (l b l' b' : Bool) (i j : ℕ)
    (hne : U.actualVertexOwnerAt S k r (l,b,i)≠U.actualVertexOwnerAt S k r (l',b',j)) :
    actualAmalgamLimitRead (B.amalgam U S k gap bits) r hr l b i ≠
      actualAmalgamLimitRead (B.amalgam U S k gap bits) r hr l' b' j := by
  unfold ActualNonbitBank.amalgam
  rw [GlobalDiagramFields.actualAmalgam_readPath,GlobalDiagramFields.actualAmalgam_readPath]
  exact B.path_at_sitesDistinct bits r hr l b l' b' i j hne

end PhysicalPathConsumer
end CommonMiddleWindow
#print axioms CommonMiddleWindow.ActualNonbitBank.actual_path_at_sitesDistinct

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 7000
section ReshuffledBottomSections
variable {I : Type v} {J : Type u} {X : Type w}
    [TopologicalSpace X] {A : J→Type*} [∀ j,TopologicalSpace (A j)] {B : Set J}

def printedReshuffledBottomRestriction
    (fibre : ∀ j : B,A j.1 ≃ₜ X) (F : Finset B)
    (e : printedBottomSelected B F↪I) (d : I→X) :
    selectedPayloads A (printedBottomSelected B F) := fun j=>
  (fibre ⟨j.val,by obtain ⟨k,_,hk⟩ := j.prop;exact hk ▸ k.prop⟩).symm (d (e j))

/-- Every injectively assigned tuple of actual values in the bank is
a coordinate restriction along one finite injection. -/
theorem printedReshuffledBottomRestriction_of_actualPayloads
    (fibre : ∀ j : B,A j.1 ≃ₜ X) (F : Finset B) (d : I→X)
    (v : printedBottomSelected B F→X) (hI : Injective v)
    (hV : ∀ j,v j∈range d) :
    ∃ e : printedBottomSelected B F↪I,
      ∀ j,d (e j)=v j ∧
        fibre ⟨j.val,by obtain ⟨k,_,hk⟩ := j.prop;exact hk ▸ k.prop⟩
          (printedReshuffledBottomRestriction fibre F e d j)=v j := by
  choose p hp using hV
  let e : printedBottomSelected B F↪I :=
    ⟨p,fun j k h=>hI ((hp j).symm.trans ((congrArg d h).trans (hp k)))⟩
  refine ⟨e,fun j=>⟨hp j,?_⟩⟩
  simp only [printedReshuffledBottomRestriction,Homeomorph.apply_symm_apply]
  exact hp j

theorem printedBottomSections_generic_for_every_finite_reshuffle
    [Countable I] [Countable J] [PolishSpace X] [Nonempty X] [∀ j,PolishSpace (A j)]
    (fibre : ∀ j : B,A j.1 ≃ₜ X)
    (O : ℕ→Set (∀ j,A j)) (hO : ∀ n,IsOpen (O n)) (hD : ∀ n,Dense (O n)) :
    {d : I→X | ∀ (F : Finset B) (e : printedBottomSelected B F↪I) n,
      CommonMiddleWindow.printsDenseSection A (printedBottomSelected B F)
        (printedReshuffledBottomRestriction fibre F e d) (O n)}∈residual (I→X) := by
  apply eventually_countable_forall.mpr
  intro F
  let Q := printedBottomSelected B F
  letI : Finite Q := ((F.finite_toSet).image Subtype.val).to_subtype
  letI : Countable (Q↪I) :=
    (show Injective (fun e : Q↪I=>(e : Q→I)) from Function.Embedding.coe_injective).countable
  apply eventually_countable_forall.mpr
  intro e
  let H : selectedPayloads A Q ≃ₜ (Q→X) :=
    Homeomorph.piCongrRight (fun j : Q=>fibre ⟨j.val,by obtain ⟨k,_,hk⟩ := j.prop;exact hk ▸ k.prop⟩)
  let G : Set (selectedPayloads A Q) := {p | ∀ n,CommonMiddleWindow.printsDenseSection A Q p (O n)}
  have hG : G∈residual (selectedPayloads A Q) := simultaneous_payload_sections A Q O hO hD
  have hE : IsOpenQuotientMap (H.symm : (Q→X)→selectedPayloads A Q) :=
    ⟨H.symm.surjective,H.symm.continuous,H.symm.isOpenMap⟩
  have hG' := residual_preimage_of_openQuotientMap hE hG
  exact residual_preimage_of_openQuotientMap (printedCoordinateRestriction_open e) hG'

end ReshuffledBottomSections
#print axioms printedReshuffledBottomRestriction_of_actualPayloads
#print axioms printedBottomSections_generic_for_every_finite_reshuffle

namespace CommonMiddleWindow
section ThreeViewArbitraryBottom
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)
    (gap : PrintedWidthTwo (L:=L) a)

def ThreeViewBottomTests.adjacentReshuffles (T : U.ThreeViewBottomTests S k)
    (l : Bool) (d : U.ActualBottomBank S k) : Prop :=
  ∀ (F : Finset (U.adjacentBottomOwners S k l))
    (e : printedBottomSelected (U.adjacentBottomOwners S k l) F↪U.VertexQuotient S k (actualBottomRank k)) n,
      printsDenseSection (fun c : U.AdjacentExactCoordinate S k l=>c.val.Fibre)
        (printedBottomSelected (U.adjacentBottomOwners S k l) F)
        (printedReshuffledBottomRestriction (U.adjacentBottomFibre S k l) F e d)
          (T.adjacent l n)

def ThreeViewBottomTests.independentReshuffles (T : U.ThreeViewBottomTests S k)
    (d : U.ActualBottomBank S k) : Prop :=
  ∀ (F : Finset (independentBottomOwners k))
    (e : printedBottomSelected (independentBottomOwners k) F↪U.VertexQuotient S k (actualBottomRank k)) n,
      printsDenseSection (fun c : PrintedIndependentSite k.1=>c.Fibre (printedDiagramSpec S) k.1)
        (printedBottomSelected (independentBottomOwners k) F)
        (printedReshuffledBottomRestriction (independentBottomFibre S k) F e d)
          (T.endpointFields U S k n)

def ThreeViewBottomTests.admitsReshuffles (T : U.ThreeViewBottomTests S k)
    (d : U.ActualBottomBank S k) : Prop :=
  (∀ l,T.adjacentReshuffles U S k l d) ∧ T.independentReshuffles U S k d

theorem ThreeViewBottomTests.adjacent_genericReshuffles [Countable (Rank a)]
    (T : U.ThreeViewBottomTests S k) (l : Bool) :
    {d | T.adjacentReshuffles U S k l d}∈residual (U.ActualBottomBank S k) := by
  letI : PolishSpace PrintedCantor := shapeEntryPolish (.base (r:=actualBottomRank k) rfl)
  letI := U.countableActualVertexOwners S k (actualBottomRank k)
  letI : Countable (PrintedPairOccurrence a) := printedPairOccurrence_countable
  letI : Countable (U.AdjacentExactCoordinate S k l) :=
    (Set.countable_range ((U.endpointPair l).occurrenceOwner S k)).to_subtype
  letI (c : U.AdjacentExactCoordinate S k l) : PolishSpace c.val.Fibre := c.val.fibrePolish
  exact printedBottomSections_generic_for_every_finite_reshuffle (A:=fun c : U.AdjacentExactCoordinate S k l=>c.val.Fibre)
    (U.adjacentBottomFibre S k l) (T.adjacent l) (T.adjacentOpen l) (T.adjacentDense l)

theorem ThreeViewBottomTests.independent_genericReshuffles [Countable (Rank a)]
    (T : U.ThreeViewBottomTests S k) :
    {d | T.independentReshuffles U S k d}∈residual (U.ActualBottomBank S k) := by
  letI : PolishSpace PrintedCantor := shapeEntryPolish (.base (r:=actualBottomRank k) rfl)
  letI := U.countableActualVertexOwners S k (actualBottomRank k)
  letI (j : PrintedIndependentSite (a:=a) k.1) :
      PolishSpace (j.Fibre (printedDiagramSpec S) k.1) := shapeEntryPolish _
  let E := printedIndependentFields (printedDiagramSpec S) k.1
  have hOpen (n : ℕ) : IsOpen (T.endpointFields U S k n) :=
    (T.endpointOpen n).preimage E.symm.continuous
  have hDense (n : ℕ) : Dense (T.endpointFields U S k n) :=
    (show IsOpenQuotientMap E.symm from ⟨E.symm.surjective,E.symm.continuous,E.symm.isOpenMap⟩).dense_preimage_iff.mpr
      (T.endpointDense n)
  exact printedBottomSections_generic_for_every_finite_reshuffle
    (A:=fun c : PrintedIndependentSite (a:=a) k.1=>c.Fibre (printedDiagramSpec S) k.1)
    (independentBottomFibre S k) (T.endpointFields U S k) hOpen hDense

theorem ThreeViewBottomTests.admits_genericReshuffles [Countable (Rank a)]
    (T : U.ThreeViewBottomTests S k) :
    {d | T.admitsReshuffles U S k d}∈residual (U.ActualBottomBank S k) := by
  have both : {d | ∀ l,T.adjacentReshuffles U S k l d}∈residual (U.ActualBottomBank S k) :=
    eventually_countable_forall.mpr (T.adjacent_genericReshuffles U S k)
  exact inter_mem both (T.independent_genericReshuffles U S k)

theorem existsActualNonbitBank_admitting_reshuffles [Countable (Rank a)]
    (T : U.ThreeViewBottomTests S k) :
    ∃ B : U.ActualNonbitBank S k gap T,T.admitsReshuffles U S k B.bottom := by
  letI : PolishSpace PrintedCantor := shapeEntryPolish (.base (r:=actualBottomRank k) rfl)
  letI := U.countableActualVertexOwners S k (actualBottomRank k)
  letI : Nonempty (U.ActualBottomBank S k) := ⟨fun _ _=>false⟩
  have hInj : {d : U.ActualBottomBank S k | Injective d}∈residual _ :=
    printedPathBank_genericDistinct
  obtain ⟨G,hG,_,hD⟩ := mem_residual.mp
    (inter_mem hInj (inter_mem (T.admits_genericBanks U S k gap) (T.admits_genericReshuffles U S k)))
  obtain ⟨d,hd⟩ := hD.nonempty.mono hG
  obtain ⟨p,hp⟩ := U.existsActualPathBankDistinct S k
  exact ⟨⟨d,hd.1,hd.2.1,p,hp⟩,hd.2.2⟩

end ThreeViewArbitraryBottom
end CommonMiddleWindow
#print axioms CommonMiddleWindow.ThreeViewBottomTests.admits_genericReshuffles
#print axioms CommonMiddleWindow.existsActualNonbitBank_admitting_reshuffles

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPayloadSections_pull_to_physical_bank
#print axioms InvariantsUniversality.Chapter4.Interval.printedPathBank_genericDistinct

#print axioms InvariantsUniversality.Chapter4.Interval.printedPathBank_genericDistinct_afterFixedWarps
