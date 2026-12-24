import PrintedClassHitTestIncidence843

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.ClassHitTests
noncomputable section

/-- The interval endpoints are actual natural numbers, starting at 0. -/
structure FiniteBlockPartition where
  endpoint : ℕ→ℕ
  starts_zero : endpoint 0=0
  strictly : StrictMono endpoint

theorem FiniteBlockPartition.endpoint_ge (u : FiniteBlockPartition) (n : ℕ) :
    n≤u.endpoint n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (u.strictly (Nat.lt_succ_self _)))

def FiniteBlockPartition.blockIndex (u : FiniteBlockPartition) (x : ℕ) : ℕ :=
  Nat.find (show ∃ j : ℕ, x < u.endpoint (j+1) from
    ⟨x,(Nat.lt_succ_self x).trans_le (u.endpoint_ge (x+1))⟩)

theorem FiniteBlockPartition.blockIndex_eq (u : FiniteBlockPartition) (i x : ℕ)
    (low : u.endpoint i≤x) (high : x<u.endpoint (i+1)) : u.blockIndex x=i := by
  let hx : ∃ j : ℕ, x < u.endpoint (j+1) :=
    ⟨x,(Nat.lt_succ_self x).trans_le (u.endpoint_ge (x+1))⟩
  change Nat.find hx = i
  have hle : Nat.find hx ≤ i := Nat.find_min' _ high
  by_contra hn
  have hlt : Nat.find hx < i := lt_of_le_of_ne hle hn
  have e := u.strictly.monotone (Nat.succ_le_of_lt hlt)
  exact (not_lt_of_ge (e.trans low)) (Nat.find_spec hx)

/-- A deterministic recurrent label schedule. Every finite word is
offered with bounded gaps; a trailing false guarantees nonempty blocks. -/
def ruler (n : ℕ) : ℕ :=
  if n%2=0 then 0 else ruler (n/2)+1
termination_by n
decreasing_by omega

theorem ruler_even (k : ℕ) : ruler (2*k)=0 := by
  rw [ruler,ite_eq_left (by omega)]

theorem ruler_odd (k : ℕ) : ruler (2*k+1)=ruler k+1 := by
  rw [ruler,ite_eq_right (by omega),show (2*k+1)/2=k by omega]

theorem ruler_gap (k N : ℕ) : ∃ m,N≤m ∧ m<N+2^(k+1) ∧ ruler m=k := by
  induction k generalizing N with
  | zero =>
    refine ⟨2*((N+1)/2),by omega,by omega,ruler_even _⟩
  | succ k ih =>
    obtain ⟨i,hl,hu,hi⟩ := ih (N/2)
    refine ⟨2*i+1,by omega,?_,by rw [ruler_odd,hi]⟩
    rw [pow_succ]
    omega

def rawWordEnumeration (n : ℕ) : Word := (Encodable.decode n).getD []

theorem rawWordEnumeration_surj : Surjective rawWordEnumeration := by
  intro p
  exact ⟨Encodable.encode p,by simp [rawWordEnumeration]⟩

def scheduledLabel (i : ℕ) : Word := rawWordEnumeration (ruler i)++[false]

theorem scheduledLabel_recurrence (p : Word) :
    ∃ d : ℕ, 0 < d ∧ ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ j < i + d ∧ scheduledLabel j=p++[false] := by
  obtain ⟨k,hk⟩ := rawWordEnumeration_surj p
  refine ⟨2^(k+1),by positivity,?_⟩
  intro i
  obtain ⟨j,hl,hu,hj⟩ := ruler_gap k i
  exact ⟨j,hl,hu,by rw [scheduledLabel,hj,hk]⟩

def digitLabel (u : FiniteBlockPartition) (n : ℕ) : Word := scheduledLabel (u.blockIndex n)

def encodeWord (u : FiniteBlockPartition) (p : NatWord) : Word := p.flatMap (digitLabel u)

theorem encodeWord_length (u : FiniteBlockPartition) (p : NatWord) :
    p.length≤(encodeWord u p).length := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons i p ih =>
    simp only [encodeWord,List.flatMap_cons,List.length_append,List.length_cons] at *
    have he : 0<(digitLabel u i).length := by simp [digitLabel,scheduledLabel]
    omega

theorem seqPrefix_take {X : Type*} (x : ℕ→X) (m n : ℕ) (h : m≤n) :
    (List.ofFn (fun i : Fin n=>x i)).take m = List.ofFn (fun i : Fin m=>x i) := by
  refine List.ext_getElem (by simp [List.length_take,min_eq_left h]) ?_
  intro i hi hj
  simp only [List.getElem_take,List.getElem_ofFn]

theorem seqPrefix_append_right {X : Type*} (x : ℕ→X) {m n : ℕ} (h : m≤n) :
    ∃ p,(List.ofFn (fun i : Fin n=>x i))=List.ofFn (fun i : Fin m=>x i)++p := by
  refine ⟨(List.ofFn (fun i : Fin n=>x i)).drop m,?_⟩
  rw [←seqPrefix_take x m n h,List.take_append_drop]

def encodePath (u : FiniteBlockPartition) (x : Baire) : Tape := fun i=>
  (encodeWord u (natPrefix x (i+1)))[i]'(by
    have h := encodeWord_length u (natPrefix x (i+1))
    rw [natPrefix_len] at h
    omega)

theorem encodePath_prefix (u : FiniteBlockPartition) (x : Baire) (n : ℕ) :
    tapePrefix (encodePath u x) (encodeWord u (natPrefix x n)).length =
      encodeWord u (natPrefix x n) := by
  refine List.ext_getElem (by rw [prefix_length]) ?_
  intro i _ hi
  let m := max n (i+1)
  obtain ⟨p,ep⟩ := seqPrefix_append_right x (show n≤m from le_max_left _ _)
  obtain ⟨v,ev⟩ := seqPrefix_append_right x (show i+1≤m from le_max_right _ _)
  have e₁ : encodeWord u (natPrefix x m)=encodeWord u (natPrefix x n)++encodeWord u p := by
    unfold encodeWord natPrefix
    rw [ep,List.flatMap_append]
  have e₂ : encodeWord u (natPrefix x m)=encodeWord u (natPrefix x (i+1))++encodeWord u v := by
    unfold encodeWord natPrefix
    rw [ev,List.flatMap_append]
  have hi' : i<(encodeWord u (natPrefix x (i+1))).length := by
    have h := encodeWord_length u (natPrefix x (i+1))
    rw [natPrefix_len] at h
    omega
  have hbig : i<(encodeWord u (natPrefix x m)).length := by
    rw [e₁,List.length_append]
    omega
  have ea : (encodeWord u (natPrefix x m))[i]=(encodeWord u (natPrefix x n))[i] := by
    simp only [e₁,List.getElem_append_left hi]
  have eb : (encodeWord u (natPrefix x m))[i]=(encodeWord u (natPrefix x (i+1)))[i] := by
    simp only [e₂,List.getElem_append_left hi']
  simp only [tapePrefix,List.getElem_ofFn,encodePath]
  exact eb.symm.trans ea

theorem encodePath_cont (u : FiniteBlockPartition) : Continuous (encodePath u) := by
  refine continuous_pi (fun i=>continuous_iff_continuousAt.mpr (fun x=>?_))
  let U := {y : Baire | natPrefix y (i+1)=natPrefix x (i+1)}
  have hU : IsOpen U := by
    have e := natPrefix_fiber_open (natPrefix x (i+1))
    rwa [natPrefix_len] at e
  have hm : U ∈ 𝓝 x := hU.mem_nhds (show x∈U from rfl)
  have ev : ∀ᶠ y in 𝓝 x,(fun _ : Baire=>encodePath u x i) y=encodePath u y i :=
    mem_of_superset hm (fun y hy=>by
      change natPrefix y (i+1)=natPrefix x (i+1) at hy
      change encodePath u x i=encodePath u y i
      simp only [encodePath,hy])
  exact tendsto_const_nhds.congr' ev

theorem rawCylinder_append_subset (p q : Word) : rawCylinder (p++q)⊆rawCylinder p := by
  intro x hx
  have hm : p.length≤(p++q).length := by simp
  have hh := seqPrefix_take x p.length (p++q).length hm
  change (tapePrefix x (p++q).length).take p.length=tapePrefix x p.length at hh
  change tapePrefix x (p++q).length=p++q at hx
  rw [hx,List.take_append_of_le_length le_rfl,List.take_length] at hh
  exact hh.symm

theorem rawCylinder_hasTape (p : Word) : (rawCylinder p).Nonempty := by
  let x (i : ℕ) : Bool := if h : i<p.length then p[i] else false
  refine ⟨x,?_⟩
  change tapePrefix x p.length=p
  refine List.ext_getElem (prefix_length _ _) ?_
  intro i _ hi
  simp only [tapePrefix,List.getElem_ofFn,x,dite_eq_left hi]

theorem extend_word_off_nowhereDense (F : Set Tape) (hF : IsClosed F) (hD : Dense Fᶜ)
    (p : Word) : ∃ v,Disjoint (rawCylinder (p++v)) F := by
  obtain ⟨x,xc,hp⟩ := hD.exists_mem_open (rawCylinder_open p) (rawCylinder_hasTape p)
  obtain ⟨n,hn,hsub⟩ := InvariantsUniversality.JPCube.exists_prefix hF.isOpen_compl xc p.length
  obtain ⟨v,hv⟩ := seqPrefix_append_right x hn
  change tapePrefix x n = tapePrefix x p.length++v at hv
  change tapePrefix x p.length=p at hp
  rw [hp] at hv
  refine ⟨v,disjoint_left.mpr (fun y hy hyF=>?_ )⟩
  rw [←hv,rawCylinder_at] at hy
  exact hsub hy hyF

theorem common_extension_off_nowhereDense (F : Set Tape) (hF : IsClosed F) (hD : Dense Fᶜ)
    (P : List Word) : ∃ v,∀ p∈P,Disjoint (rawCylinder (p++v)) F := by
  induction P with
  | nil => exact ⟨[],by simp⟩
  | cons p P ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := extend_word_off_nowhereDense F hF hD (p++v)
    refine ⟨v++w,?_⟩
    intro a ha
    rw [List.mem_cons] at ha
    rcases ha with e|h
    · subst a
      simpa only [List.append_assoc] using hw
    · rw [←List.append_assoc]
      exact (hv a h).mono_left (rawCylinder_append_subset _ _)

def PathBody (T : Set NatWord) : Set Baire := {x | ∀ n,natPrefix x n∈T}

def PrefixTree (T : Set NatWord) : Prop :=
  ∀ p v,p++v∈T→p∈T

def RealizeClosedTree (u : FiniteBlockPartition) (F : Set Tape) : Set NatWord :=
  {p | ∃ x : Baire,encodePath u x∈F ∧ natPrefix x p.length=p}

theorem realizeClosedTree_prefix (u : FiniteBlockPartition) (F : Set Tape) :
    PrefixTree (RealizeClosedTree u F) := by
  rintro p v ⟨x,hx,hp⟩
  refine ⟨x,hx,?_⟩
  have hm : p.length≤(p++v).length := by simp
  have e := seqPrefix_take x p.length (p++v).length hm
  change (natPrefix x (p++v).length).take p.length=natPrefix x p.length at e
  rw [hp,List.take_append_of_le_length le_rfl,List.take_length] at e
  exact e.symm

theorem realizeClosedTree_body (u : FiniteBlockPartition) (F : Set Tape) (hF : IsClosed F) :
    PathBody (RealizeClosedTree u F)=(encodePath u) ⁻¹' F := by
  ext x
  constructor
  · intro hx
    by_contra hn
    have o : IsOpen ((encodePath u) ⁻¹' Fᶜ) := hF.isOpen_compl.preimage (encodePath_cont u)
    have hnn : (encodePath u) ⁻¹' Fᶜ∈𝓝 x := o.mem_nhds (show _ from hn)
    obtain ⟨_,⟨y,n,rfl⟩,hm,hsub⟩ :=
      ((PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>ℕ)).mem_nhds_iff).mp hnn
    obtain ⟨z,hz,hp⟩ := hx n
    rw [natPrefix_len,natPrefix_eq_iff] at hp
    have hz' : z∈PiNat.cylinder y n := PiNat.mem_cylinder_iff.mpr
      (fun i hi=>(hp i hi).trans (PiNat.mem_cylinder_iff.mp hm i hi))
    exact hsub hz' hz
  · intro hx n
    exact ⟨x,hx,by rw [natPrefix_len]⟩

def MissInterval (u : FiniteBlockPartition) (T : Set NatWord)
    (P : List NatWord) (j : ℕ) : Prop :=
  ∀ p∈P,∀ l,u.endpoint j≤l→l<u.endpoint (j+1)→p++[l]∉T

def SparseForPartition (u : FiniteBlockPartition) (T : Set NatWord) : Prop :=
  ∀ P : List NatWord, ∃ d : ℕ, 0 < d ∧ ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ j < i + d ∧ MissInterval u T P j

theorem realizeClosedTree_sparse (u : FiniteBlockPartition) (F : Set Tape)
    (hF : IsClosed F) (hD : Dense Fᶜ) : SparseForPartition u (RealizeClosedTree u F) := by
  intro P
  obtain ⟨v,hv⟩ := common_extension_off_nowhereDense F hF hD (P.map (encodeWord u))
  obtain ⟨d,dpos,hd⟩ := scheduledLabel_recurrence v
  refine ⟨d,dpos,fun i=>?_⟩
  obtain ⟨j,hl,hu,hj⟩ := hd i
  refine ⟨j,hl,hu,?_⟩
  rintro p hp l le lt ⟨x,hxF,hx⟩
  have hf : natPrefix x (p.length+1)=p++[l] := by simpa only [List.length_append,List.length_singleton] using hx
  have hencode : encodeWord u (natPrefix x (p.length+1))=encodeWord u p++v++[false] := by
    rw [hf,encodeWord,List.flatMap_append,List.flatMap_singleton]
    change encodeWord u p++scheduledLabel (u.blockIndex l)=encodeWord u p++v++[false]
    rw [u.blockIndex_eq j l le lt,hj,List.append_assoc]
  have hm : encodePath u x∈rawCylinder (encodeWord u (natPrefix x (p.length+1))) :=
    encodePath_prefix u x (p.length+1)
  rw [hencode] at hm
  exact disjoint_left.mp (hv _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
    (rawCylinder_append_subset _ _ hm) hxF

/-- The available large sparse trees exist for every actual finite-block
partition, before any determinacy is used. -/
theorem large_sparse_for_each_partition {Y : Type*} (q : Tape→QuotientCarrier Y)
    (τ : Measure (QuotientCarrier Y)) (none : NoRawHit q τ)
    {A : Set Tape} (g : A→Baire) (hg : Continuous g) (large : LargeRead q τ g univ)
    (u : FiniteBlockPartition) :
    ∃ T : Set NatWord, PrefixTree T ∧ LargeRead q τ g (PathBody T) ∧ SparseForPartition u T := by
  choose U ho hd hb using fun n=>dense_open_budget (budget n) (budget_pos n)
  obtain ⟨r,hr⟩ := translate_gsmall q τ none (encodePath u∘g)
    ((encodePath_cont u).comp hg) U ho hb
  let F (n : ℕ) := (rawXor r)⁻¹' (U n)ᶜ
  let B (n : ℕ) := (encodePath u)⁻¹' F n
  have hoFF (n) : IsClosed (F n) :=
    (ho n).isClosed_compl.preimage (rawXor_translate_cont r)
  obtain ⟨e,he⟩ := rawXor_homeomorph r
  have dFF (n) : Dense (F n)ᶜ := by
    rw [show (F n)ᶜ=e ⁻¹' U n from by rw [he]; simp [F]]
    exact (hd n).preimage e.isOpenMap
  have sub : ClassSmall q τ (Subtype.val '' {t : A | g t∉⋃ n,B n}) := by
    refine classSmall_mono hr ?_
    rintro t ⟨a,ha,rfl⟩
    refine ⟨a,mem_iInter.mpr (fun n=>?_ ),rfl⟩
    by_contra hn
    exact ha (mem_iUnion.mpr ⟨n,hn⟩)
  obtain ⟨n,hL⟩ := countable_large_read q τ g B large sub
  let T := RealizeClosedTree u (F n)
  refine ⟨T,realizeClosedTree_prefix u _,?_ ,realizeClosedTree_sparse u _ (hoFF n) (dFF n)⟩
  rw [realizeClosedTree_body u _ (hoFF n)]
  exact hL


/-- Public code for the countable tree nodes. A cutoff records all nodes
with a small code and all the successor queries tested at that endpoint. -/
def nodeIndex (p : NatWord) : ℕ := Encodable.encode p
def nodeAt (i : ℕ) : NatWord := (Encodable.decode i).getD []

theorem nodeAt_index (p : NatWord) : nodeAt (nodeIndex p)=p := by
  simp [nodeAt,nodeIndex]

def reportIndices (e : ℕ) : Finset ℕ :=
  (Finset.range e).biUnion (fun j=>(Finset.range e).image (fun l=>nodeIndex (nodeAt j++[l])))

def reportCut (e : ℕ) : ℕ := e+(reportIndices e).sup (fun i=>i+1)

theorem reportCut_ge (e : ℕ) : e≤reportCut e := Nat.le_add_right _ _

theorem reportCut_mono : Monotone reportCut := by
  intro i j h
  unfold reportCut
  refine Nat.add_le_add h (Finset.sup_mono ?_)
  intro a ha
  obtain ⟨v,hv,hm⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hm
  exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_range.mpr ((Finset.mem_range.mp hv).trans_le h),
    Finset.mem_image.mpr ⟨l,Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans_le h),rfl⟩⟩

theorem reportCut_covers_successor {e j l : ℕ} (hj : j<e) (hl : l<e) :
    nodeIndex (nodeAt j++[l])<reportCut e := by
  have hm : nodeIndex (nodeAt j++[l])∈reportIndices e :=
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,
      Finset.mem_image.mpr ⟨l,Finset.mem_range.mpr hl,rfl⟩⟩
  exact (Nat.lt_succ_self _).trans_le ((Finset.le_sup (f:=fun i=>i+1) hm).trans
    (Nat.le_add_left _ _))

abbrev TreeReply := ℕ×Word
abbrev SparseHistory := List (ℕ×TreeReply)

def historyEnd (H : SparseHistory) : ℕ := ((H.getLast?).map (fun a=>a.2.1)).getD 0
def historyReport (H : SparseHistory) : Word := ((H.getLast?).map (fun a=>a.2.2)).getD []

def reportBit (w : Word) (i : ℕ) : Bool := (w[i]?).getD false

def legalTreeReply (H : SparseHistory) (d : ℕ) (a : TreeReply) : Prop :=
  historyEnd H<a.1 ∧ d<a.1 ∧ a.2.length=reportCut a.1 ∧
    ∀ i<reportCut (historyEnd H),reportBit a.2 i=reportBit (historyReport H) i

def historyStep (H : SparseHistory) (d : ℕ) (a : TreeReply) : SparseHistory := H++[(d,a)]

@[simp] theorem historyEnd_step (H : SparseHistory) (d : ℕ) (a : TreeReply) :
    historyEnd (historyStep H d a)=a.1 := by
  simp [historyEnd,historyStep]

@[simp] theorem historyReport_step (H : SparseHistory) (d : ℕ) (a : TreeReply) :
    historyReport (historyStep H d a)=a.2 := by
  simp [historyReport,historyStep]

def recordTree (T : Set NatWord) (e : ℕ) : Word := List.ofFn (fun i : Fin (reportCut e)=>
  @decide (nodeAt i.val∈T) (Classical.propDecidable _))

theorem recordTree_bits (T : Set NatWord) {e i : ℕ} (h : i<reportCut e) :
    reportBit (recordTree T e) i=true ↔ nodeAt i∈T := by
  classical
  unfold reportBit
  rw [List.getElem?_eq_getElem (show i<(recordTree T e).length from by simpa [recordTree] using h)]
  simp [recordTree]

theorem recordTree_at (T : Set NatWord) {e : ℕ} (p : NatWord) (h : nodeIndex p<reportCut e) :
    reportBit (recordTree T e) (nodeIndex p)=true ↔ p∈T := by
  rw [recordTree_bits T h,nodeAt_index]

theorem recordTree_coherent (T : Set NatWord) {i e e' : ℕ} (he : e≤e')
    (hi : i<reportCut e) : reportBit (recordTree T e') i=reportBit (recordTree T e) i :=
  Bool.eq_iff_iff.mpr ((recordTree_bits T (hi.trans_le (reportCut_mono he))).trans
    (recordTree_bits T hi).symm)

abbrev TreeI := SparseHistory→ℕ
abbrev TreeII := SparseHistory→ℕ→TreeReply

def expectedII (s : TreeII) (D : NatWord) : SparseHistory :=
  D.foldl (fun H d=>historyStep H d (s H d)) []

theorem expectedII_append (s : TreeII) (D : NatWord) (d : ℕ) :
    expectedII s (D++[d])=historyStep (expectedII s D) d (s (expectedII s D) d) := by
  simp [expectedII,List.foldl_append]

def againstI (s : TreeI) (w : ℕ→TreeReply) : ℕ→SparseHistory
  | 0 => []
  | n+1 => let H := againstI s w n; historyStep H (s H) (w n)

def againstII (s : TreeII) (v : Baire) (n : ℕ) : SparseHistory :=
  expectedII s (natPrefix v n)

theorem legalTreeReply_available (H : SparseHistory)
    (hH : (historyReport H).length=reportCut (historyEnd H)) (d : ℕ) :
    ∃ a,legalTreeReply H d a := by
  let e := max (historyEnd H) d+1
  let w := historyReport H++List.replicate (reportCut e-(historyReport H).length) false
  refine ⟨(e,w),by dsimp [e]; omega,by dsimp [e]; omega,?_ ,?_⟩
  · change w.length=reportCut e
    have hle : (historyReport H).length≤reportCut e := hH ▸ reportCut_mono (by dsimp [e]; omega)
    simp only [w,List.length_append,List.length_replicate]
    omega
  · intro i hi
    have hi' : i<(historyReport H).length := by rwa [hH]
    change reportBit w i=reportBit (historyReport H) i
    simp only [reportBit,w,List.getElem?_append_left hi']

/-- The payoff is the actual tree observed by the final coherent reports,
for the actual partition chosen along this play. -/
structure SparseTreeSuccess (G : Set NatWord→Prop) (H : ℕ→SparseHistory) where
  partition : FiniteBlockPartition
  tree : Set NatWord
  endpoints : ∀ n,partition.endpoint n=historyEnd (H n)
  reported : ∀ n p,nodeIndex p<reportCut (partition.endpoint n)→
    (reportBit (historyReport (H n)) (nodeIndex p)=true ↔ p∈tree)
  prefix_tree : PrefixTree tree
  good_tree : G tree
  sparse_tree : SparseForPartition partition tree

def WinningTreeI (G : Set NatWord→Prop) (s : TreeI) : Prop :=
  ∀ w : ℕ→TreeReply, (∀ n,legalTreeReply (againstI s w n) (s (againstI s w n)) (w n))→
    ¬Nonempty (SparseTreeSuccess G (againstI s w))

def WinningTreeII (G : Set NatWord→Prop) (s : TreeII) : Prop :=
  (∀ D d,legalTreeReply (expectedII s D) d (s (expectedII s D) d)) ∧
    ∀ v : Baire,Nonempty (SparseTreeSuccess G (againstII s v))

/-- This single countable-move game is the determinacy hypothesis for the
printed bounding lemma. Neither the tree bank nor bounding is a premise. -/
def SparseTreeGameDetermined (G : Set NatWord→Prop) : Prop :=
  (∃ s,WinningTreeI G s) ∨ (∃ s,WinningTreeII G s)

def sparseTreeGameAlphabet : (ℕ⊕TreeReply) ↪ ℕ := by
  let : Encodable (ℕ⊕TreeReply) := Encodable.ofCountable _
  exact ⟨Encodable.encode,Encodable.encode_injective⟩


def finiteReports (m : ℕ) : Finset Word :=
  Finset.univ.image (fun f : Fin m→Bool=>List.ofFn f)

theorem recordTree_finiteReports (T : Set NatWord) (e : ℕ) :
    recordTree T e∈finiteReports (reportCut e) := by
  apply Finset.mem_image.mpr
  exact ⟨_,Finset.mem_univ _,rfl⟩

def planTreeState (s : TreeI) : ℕ→ℕ×Finset SparseHistory
  | 0 => (0,{[]})
  | n+1 =>
    let previous := planTreeState s n
    let stop := max previous.1 (previous.2.sup s)+1
    (stop,previous.2.biUnion (fun H=>(finiteReports (reportCut stop)).image
      (fun r=>historyStep H (s H) (stop,r))))

def planPartition (s : TreeI) : FiniteBlockPartition where
  endpoint n := (planTreeState s n).1
  starts_zero := rfl
  strictly := strictMono_nat_of_lt_succ (fun n=>by
    change (planTreeState s n).1 < max (planTreeState s n).1
      ((planTreeState s n).2.sup s)+1
    omega)

theorem planTreeState_plays (s : TreeI) (T : Set NatWord) :
    let u := planPartition s
    let w (n : ℕ) : TreeReply := (u.endpoint (n+1),recordTree T (u.endpoint (n+1)))
    ∀ n,againstI s w n∈(planTreeState s n).2 ∧
      historyEnd (againstI s w n)=u.endpoint n ∧
      historyReport (againstI s w n)=recordTree T (u.endpoint n) := by
  intro u w n
  induction n with
  | zero =>
    refine ⟨Finset.mem_singleton_self _,rfl,?_⟩
    change []=recordTree T 0
    symm
    apply List.length_eq_zero_iff.mp
    simp [recordTree,reportCut,reportIndices]
  | succ n ih =>
    rw [againstI,historyEnd_step,historyReport_step]
    refine ⟨?_ ,rfl,rfl⟩
    change _∈(planTreeState s n).2.biUnion _
    exact Finset.mem_biUnion.mpr ⟨againstI s w n,ih.1,
      Finset.mem_image.mpr ⟨recordTree T (u.endpoint (n+1)),recordTree_finiteReports _ _,rfl⟩⟩

/-- I's adaptive finite demands are all met by a single partition fixed
before the tree is chosen. No assumption that the recorded responses are
available independently after an arbitrary change of partition. -/
theorem no_winning_tree_I (G : Set NatWord→Prop)
    (perPartition : ∀ u : FiniteBlockPartition,∃ T,
      PrefixTree T ∧ G T ∧ SparseForPartition u T) :
    ¬∃ s,WinningTreeI G s := by
  rintro ⟨s,hs⟩
  let u := planPartition s
  obtain ⟨T,hT,hG,hS⟩ := perPartition u
  let w (n : ℕ) : TreeReply := (u.endpoint (n+1),recordTree T (u.endpoint (n+1)))
  have plans (n) :
      againstI s w n∈(planTreeState s n).2 ∧
        historyEnd (againstI s w n)=u.endpoint n ∧
        historyReport (againstI s w n)=recordTree T (u.endpoint n) :=
    planTreeState_plays s T n
  refine hs w ?_ ⟨⟨u,T,fun n=>(plans n).2.1.symm,?_,hT,hG,hS⟩⟩
  · intro n
    have p := plans n
    have demand : s (againstI s w n)≤(planTreeState s n).2.sup s := Finset.le_sup p.1
    refine ⟨p.2.1 ▸ u.strictly (Nat.lt_succ_self n),?_ ,by simp [w,recordTree],?_⟩
    · change s (againstI s w n) < max (planTreeState s n).1 ((planTreeState s n).2.sup s)+1
      omega
    · intro i hi
      rw [p.2.1] at hi
      rw [p.2.2]
      exact recordTree_coherent T (u.strictly.monotone (Nat.le_succ n)) hi
  · intro n p hp
    rw [(plans n).2.2,recordTree_at T p hp]

theorem sparse_winning_tree_II (G : Set NatWord→Prop)
    (perPartition : ∀ u : FiniteBlockPartition,∃ T,
      PrefixTree T ∧ G T ∧ SparseForPartition u T) (det : SparseTreeGameDetermined G) :
    ∃ s,WinningTreeII G s := det.resolve_left (no_winning_tree_I G perPartition)

#print axioms no_winning_tree_I
#print axioms sparse_winning_tree_II

#print axioms legalTreeReply_available
#print axioms sparseTreeGameAlphabet

#print axioms large_sparse_for_each_partition

end
end InvariantsUniversality.Chapter8.ClassHitTests
