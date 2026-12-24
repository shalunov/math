import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import IUWholePrefixClassUpper

namespace InvariantsUniversality.Chapter4.VirtualBaire
open Set Filter Topology MeasureTheory
noncomputable section
variable {X : Type*} [TopologicalSpace X]

def RectComeager (U V : Set X) (P : X→X→Prop) : Prop :=
  IsMeagre (U×ˢV \ {p : X×X | P p.1 p.2})

theorem RectComeager.trim {U V U' V' : Set X} {P : X→X→Prop}
    (h : RectComeager U V P) (hU : U'⊆U) (hV : V'⊆V) :
    RectComeager U' V' P := by
  unfold RectComeager at *
  apply h.mono
  intro z hz
  exact ⟨⟨hU hz.1.1,hV hz.1.2⟩,hz.2⟩

theorem RectComeager.forward {U V : Set X} {P Q : X→X→Prop}
    (h : RectComeager U V P) (hs : ∀ x∈U,∀ y∈V,P x y → Q x y) :
    RectComeager U V Q := by
  unfold RectComeager at *
  apply h.mono
  intro z hz
  exact ⟨hz.1,fun hp => hz.2 (hs z.1 hz.1.1 z.2 hz.1.2 hp)⟩

theorem RectComeager.flip {U V : Set X} {P : X→X→Prop}
    (h : RectComeager U V P) : RectComeager V U (fun y x => P x y) := by
  unfold RectComeager at *
  have h' := h.preimage_of_isOpenMap continuous_swap (Homeomorph.prodComm X X).isOpenMap
  apply h'.mono
  intro z hz
  exact ⟨⟨hz.1.2,hz.1.1⟩,hz.2⟩

theorem RectComeager.all {I : Type*} [Countable I] {U V : Set X} {P : I→X→X→Prop}
    (h : ∀ i,RectComeager U V (P i)) : RectComeager U V (fun x y => ∀ i,P i x y) := by
  refine (isMeagre_iUnion h).mono ?_
  intro z hz
  obtain ⟨i,hi⟩ := not_forall.mp hz.2
  exact mem_iUnion.mpr ⟨i,hz.1,hi⟩

theorem local_comeager_rectangle_of_nonmeagre {U V : Set X} {P : X→X→Prop}
    (hU : IsOpen U) (hV : IsOpen V)
    (hP : BaireMeasurableSet {p : X×X | P p.1 p.2})
    (hN : ¬IsMeagre ((U×ˢV)∩{p : X×X | P p.1 p.2})) :
    ∃ U' V', IsOpen U' ∧ U'.Nonempty ∧ IsOpen V' ∧ V'.Nonempty ∧ U'⊆U ∧ V'⊆V ∧
      RectComeager U' V' P := by
  let S := (U×ˢV)∩{p : X×X | P p.1 p.2}
  obtain ⟨O,hO,hSO⟩ := ((hU.prod hV).baireMeasurableSet.inter hP).residualEq_isOpen
  have hm : IsMeagre {z : X×X | ¬(z∈S ↔ z∈O)} := by
    change {z : X×X | ¬(z∈S ↔ z∈O)}ᶜ ∈ residual _
    filter_upwards [Filter.eventuallyEqSet_iff.mp hSO] with z hz
    exact fun h => h hz
  have hNe : (O∩(U×ˢV)).Nonempty := by
    by_contra hh
    apply hN
    apply hm.mono
    intro z hz hz'
    exact hh ⟨z,hz'.mp hz,hz.1⟩
  obtain ⟨⟨x,y⟩,hxy⟩ := hNe
  obtain ⟨U',V',hoU,hoV,hx,hy,hs⟩ := isOpen_prod_iff.mp (hO.inter (hU.prod hV)) x y hxy
  refine ⟨U',V',hoU,⟨x,hx⟩,hoV,⟨y,hy⟩,fun x' hx' => (hs (show (x',y)∈U'×ˢV' from ⟨hx',hy⟩)).2.1,
    fun y' hy' => (hs (show (x,y')∈U'×ˢV' from ⟨hx,hy'⟩)).2.2,?_⟩
  unfold RectComeager
  apply hm.mono
  intro z hz
  change ¬(z∈S ↔ z∈O)
  intro hz'
  exact hz.2 (hz'.mpr (hs hz.1).1).2

theorem rect_generic_of_dense_local [BaireSpace (X×X)] {U V : Set X} {P : X→X→Prop}
    (hU : IsOpen U) (hV : IsOpen V)
    (hP : BaireMeasurableSet {p : X×X | P p.1 p.2})
    (hLocal : ∀ U₀ V₀, IsOpen U₀ → U₀.Nonempty → IsOpen V₀ → V₀.Nonempty → U₀⊆U → V₀⊆V →
      ∃ U₁ V₁, IsOpen U₁ ∧ U₁.Nonempty ∧ IsOpen V₁ ∧ V₁.Nonempty ∧ U₁⊆U₀ ∧ V₁⊆V₀ ∧
        RectComeager U₁ V₁ P) : RectComeager U V P := by
  by_contra h
  have hC : BaireMeasurableSet {z : X×X | ¬P z.1 z.2} := hP.compl
  obtain ⟨U₀,V₀,oU,nU,oV,nV,sU,sV,hm⟩ :=
    local_comeager_rectangle_of_nonmeagre (P:=fun x y => ¬P x y) hU hV hC (by exact h)
  obtain ⟨U₁,V₁,oU',nU',oV',nV',ssU,ssV,hm'⟩ := hLocal U₀ V₀ oU nU oV nV sU sV
  have hm₁ := hm.trim ssU ssV
  apply not_isMeagre_of_isOpen (oU'.prod oV') (nU'.prod nV')
  unfold RectComeager at hm₁ hm'
  apply (hm₁.union hm').mono
  intro z hz
  by_cases h : P z.1 z.2
  · exact Or.inl ⟨hz,fun nh => nh h⟩
  · exact Or.inr ⟨hz,h⟩

theorem some_match_on_subrectangle [BaireSpace (X×X)] {I : Type*} [Countable I]
    {U V : Set X} {P : I→X→X→Prop}
    (hU : IsOpen U) (nU : U.Nonempty) (hV : IsOpen V) (nV : V.Nonempty)
    (mP : ∀ i,BaireMeasurableSet {p : X×X | P i p.1 p.2})
    (h : RectComeager U V (fun x y => ∃ i,P i x y)) :
    ∃ i U' V', IsOpen U' ∧ U'.Nonempty ∧ IsOpen V' ∧ V'.Nonempty ∧ U'⊆U ∧ V'⊆V ∧
      RectComeager U' V' (P i) := by
  have hn : ∃ i, ¬IsMeagre ((U×ˢV)∩{p : X×X | P i p.1 p.2}) := by
    by_contra! hr
    apply not_isMeagre_of_isOpen (hU.prod hV) (nU.prod nV)
    refine ((isMeagre_iUnion hr).union h).mono ?_
    intro z hz
    by_cases hi : ∃ i,P i z.1 z.2
    · obtain ⟨i,he⟩ := hi
      exact Or.inl (mem_iUnion.mpr ⟨i,hz,he⟩)
    · exact Or.inr ⟨hz,hi⟩
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,local_comeager_rectangle_of_nonmeagre hU hV (mP i) hi⟩

theorem rect_generic_comp [BaireSpace (X×X)] [BaireSpace (X×(X×X))]
    {U V W : Set X} {P Q R : X→X→Prop}
    (oU : IsOpen U) (oV : IsOpen V) (nV : V.Nonempty) (oW : IsOpen W)
    (hR : BaireMeasurableSet {z : X×X | R z.1 z.2})
    (tr : ∀ x y z,P x y → Q y z → R x z)
    (hP : RectComeager U V P) (hQ : RectComeager V W Q) :
    RectComeager U W R := by
  by_contra h
  have hC : BaireMeasurableSet {z : X×X | ¬R z.1 z.2} := hR.compl
  obtain ⟨U',W',oU',nU',oW',nW',sU,sW,hC'⟩ := local_comeager_rectangle_of_nonmeagre (P:=fun x y => ¬R x y) oU oW hC (by exact h)
  let p12 := fun z : X×(X×X) => (z.1,z.2.1)
  let p13 := fun z : X×(X×X) => (z.1,z.2.2)
  have h12 : Continuous p12 := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have h13 : Continuous p13 := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have o12 : IsOpenMap p12 := IsOpenMap.id.prodMap isOpenMap_fst
  have o13 : IsOpenMap p13 := IsOpenMap.id.prodMap isOpenMap_snd
  have H12 := hP.trim sU (Subset.rfl : V⊆V)
  have H23 := hQ.trim (Subset.rfl : V⊆V) sW
  unfold RectComeager at H12 H23 hC'
  have a12 := H12.preimage_of_isOpenMap h12 o12
  have a23 := H23.preimage_of_isOpenMap
    (continuous_snd : Continuous (Prod.snd : X×(X×X) → X×X)) isOpenMap_snd
  have a13 := hC'.preimage_of_isOpenMap h13 o13
  apply not_isMeagre_of_isOpen (oU'.prod (oV.prod oW')) (nU'.prod (nV.prod nW'))
  apply ((a12.union a23).union a13).mono
  intro z hz
  have hU' := hz.1
  have hV' := hz.2.1
  have hW' := hz.2.2
  by_cases hp : P z.1 z.2.1
  · by_cases hq : Q z.2.1 z.2.2
    · exact Or.inr ⟨⟨hU',hW'⟩,fun hr => hr (tr z.1 z.2.1 z.2.2 hp hq)⟩
    · exact Or.inl (Or.inr ⟨⟨hV',hW'⟩,hq⟩)
  · exact Or.inl (Or.inl ⟨⟨hU',hV'⟩,hp⟩)

#print axioms rect_generic_of_dense_local
#print axioms rect_generic_comp
#print axioms some_match_on_subrectangle

end
end InvariantsUniversality.Chapter4.VirtualBaire

universe u

namespace InvariantsUniversality.Chapter4.VirtualBaire
open Set Filter Topology MeasureTheory Function Order Ordinal
open Chapter4.Interval
noncomputable section
set_option linter.unusedSectionVars false

/-- Ordinary countably branching well-founded code trees for the actual FS constructors. -/
inductive JumpTree : Type
  | real : JumpTree
  | step : JumpTree → JumpTree
  | limit : (ℕ→JumpTree) → JumpTree

def JumpTree.small : JumpTree→Code
  | .real => Cantor
  | .step q => Jump q.small
  | .limit f => Product (fun n => (f n).small)

def JumpTree.full : JumpTree→Type
  | .real => ℕ→Bool
  | .step q => {v : Set q.full // v.Nonempty}
  | .limit f => ∀ n,(f n).full

def JumpTree.default : (q : JumpTree)→q.full
  | .real => fun _ => false
  | .step q => ⟨{q.default},Set.singleton_nonempty _⟩
  | .limit f => fun n => (f n).default

@[instance_reducible] def JumpTree.smallTop : (q : JumpTree)→TopologicalSpace q.small.carrier
  | .real => inferInstanceAs (TopologicalSpace (ℕ→Bool))
  | .step q => @Pi.topologicalSpace ℕ (fun _ => q.small.carrier) (fun _ => q.smallTop)
  | .limit f => @Pi.topologicalSpace ℕ (fun n => (f n).small.carrier) (fun n => (f n).smallTop)

theorem JumpTree.small_polish (q : JumpTree) :
    @PolishSpace q.small.carrier q.smallTop := by
  induction q with
  | real =>
    let f : Bool→ℕ := fun x => if x then 1 else 0
    have hf : Continuous f := continuous_of_discreteTopology
    have hi : Injective f := by intro x y h; cases x <;> cases y <;> simp_all [f]
    let _ : PolishSpace Bool := (hf.isClosedEmbedding hi).polishSpace
    exact inferInstanceAs (PolishSpace (ℕ→Bool))
  | step q ih =>
    let _ := q.smallTop
    let _ : PolishSpace q.small.carrier := ih
    exact inferInstanceAs (PolishSpace (ℕ→q.small.carrier))
  | limit f ih =>
    let _ (i : ℕ) := (f i).smallTop
    let _ (i : ℕ) : PolishSpace (f i).small.carrier := ih i
    exact inferInstanceAs (PolishSpace (∀ i,(f i).small.carrier))

theorem JumpTree.small_borel (q : JumpTree) :
    @BorelSpace q.small.carrier q.smallTop inferInstance := by
  induction q with
  | real => exact inferInstanceAs (BorelSpace (ℕ→Bool))
  | step q ih =>
    let _ := q.smallTop
    let _ : PolishSpace q.small.carrier := q.small_polish
    let _ : BorelSpace q.small.carrier := ih
    exact inferInstanceAs (BorelSpace (ℕ→q.small.carrier))
  | limit f ih =>
    let _ (i : ℕ) := (f i).smallTop
    let _ (i : ℕ) : PolishSpace (f i).small.carrier := (f i).small_polish
    let _ (i : ℕ) : BorelSpace (f i).small.carrier := ih i
    exact inferInstanceAs (BorelSpace (∀ i,(f i).small.carrier))

theorem JumpTree.small_rel_borel (q : JumpTree) : BorelRel q.small := by
  induction q with
  | real =>
    change BorelRel Cantor
    simpa only [fs_zero] using fsBorel (defaultLadderSystem.{0}) 0
  | step _ ih => exact jumpBorel ih
  | limit f ih => exact productBorel _ ih

def JumpTree.forOrdinal (L : LadderSystem.{u}) (a : Ordinal.{u}) : JumpTree :=
  Ordinal.limitRecOn a JumpTree.real (fun _ => JumpTree.step)
    (fun a ha prev => JumpTree.limit (fun n => prev (L.stages a ha n).1 (L.stages a ha n).2))

theorem JumpTree.small_forOrdinal (L : LadderSystem.{u}) (a : Ordinal.{u}) :
    (JumpTree.forOrdinal L a).small = FS L a := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [JumpTree.forOrdinal,Ordinal.limitRecOn_zero,fs_zero]; rfl
  | add_one a ih =>
    rw [JumpTree.forOrdinal,Ordinal.limitRecOn_add_one,fs_add_one]
    change Jump (JumpTree.forOrdinal L a).small = Jump (FS L a)
    rw [ih]
  | limit a ha ih =>
    rw [JumpTree.forOrdinal,Ordinal.limitRecOn_limit _ _ _ _ ha,fs_limit L ha]
    change Product (fun n => (JumpTree.forOrdinal L (L.stages a ha n).1).small) = _
    congr 1
    funext n
    exact ih _ (L.stages a ha n).2

def JumpTree.injectNat (q : JumpTree) : ℕ ↪ q.full := by
  induction q with
  | real =>
    refine ⟨fun i (n : ℕ) => decide (n=i),?_⟩
    intro i j h
    have h' := congrFun h i
    simpa using h'.symm
  | step q ih =>
    refine ⟨fun n => ⟨{ih n},Set.singleton_nonempty _⟩,?_⟩
    intro i j h
    exact ih.injective (Set.singleton_injective (congrArg Subtype.val h))
  | limit f ih =>
    let e (n : ℕ) (m : ℕ) : (f m).full :=
      if h : m=0 then cast (congrArg (fun k => (f k).full) h.symm) (ih 0 n)
      else (f m).default
    refine ⟨e,?_⟩
    intro i j h
    exact (ih 0).injective (by simpa [e] using congrFun h 0)

/-- Single honest discrete alphabet, independent of the height and ladder. -/
def NameAlphabet : Type := Σ q : JumpTree,q.full

instance : TopologicalSpace NameAlphabet := ⊥
instance : DiscreteTopology NameAlphabet := ⟨rfl⟩
instance : Nonempty NameAlphabet := ⟨⟨.real, JumpTree.real.default⟩⟩

abbrev NameTape := ℕ→NameAlphabet

theorem nameTape_baire : BaireSpace NameTape := inferInstance
theorem nameTape_pair_baire : BaireSpace (NameTape×NameTape) := inferInstance
theorem nameTape_cube_baire : BaireSpace (NameTape×(NameTape×NameTape)) := inferInstance

instance nameTapeBorelMeasurable : MeasurableSpace NameTape := borel NameTape
instance : BorelSpace NameTape := ⟨rfl⟩

def JumpTree.request (q : JumpTree) (a : NameAlphabet) : q.full := by
  classical
  exact if h : a.1=q then cast (congrArg JumpTree.full h) a.2 else q.default

theorem JumpTree.request_exact (q : JumpTree) (v : q.full) : q.request ⟨q,v⟩=v := by
  simp [JumpTree.request]

def JumpTree.chooseTag (q : JumpTree) (v : {v : Set q.full // v.Nonempty})
    (a : NameAlphabet) : q.full := by
  classical
  exact if q.request a ∈ v.val then q.request a else v.2.choose

theorem JumpTree.chooseTag_mem (q : JumpTree) (v : {v : Set q.full // v.Nonempty})
    (a : NameAlphabet) : q.chooseTag v a∈v.val := by
  classical
  unfold JumpTree.chooseTag
  split_ifs with h
  · exact h
  · exact v.2.choose_spec

theorem JumpTree.chooseTag_exact (q : JumpTree) (v : {v : Set q.full // v.Nonempty})
    {b : q.full} (hb : b∈v.val) :
    q.chooseTag v ⟨q,b⟩=b := by simp [chooseTag,q.request_exact,hb]

def JumpTree.name : (q : JumpTree)→q.full→NameTape→q.small.carrier
  | .real,v,_ => v
  | .step q,v,x => fun n => q.name (q.chooseTag v (x n)) x
  | .limit f,v,x => fun n => (f n).name (v n) x

theorem JumpTree.name_continuous (q : JumpTree) (v : q.full) :
    @Continuous NameTape q.small.carrier inferInstance q.smallTop (q.name v) := by
  induction q with
  | real =>
    exact @continuous_const NameTape (ℕ→Bool) inferInstance inferInstance v
  | limit f ih =>
    let _ (i : ℕ) := (f i).smallTop
    exact continuous_pi (fun i => ih i (v i))
  | step q ih =>
    let _ := q.smallTop
    change Continuous (fun x : NameTape => fun n => q.name (q.chooseTag v (x n)) x)
    apply continuous_pi
    intro n
    apply continuous_iff_continuousAt.mpr
    intro x
    have hm := (ih (q.chooseTag v (x n))).continuousAt (x:=x)
    have ho : IsOpen {y : NameTape | y n=x n} := by
      change IsOpen ((fun y : NameTape => y n) ⁻¹' ({x n}:Set NameAlphabet))
      exact (isOpen_discrete _).preimage (continuous_apply n)
    have hN : {y : NameTape | y n=x n} ∈ 𝓝 x := ho.mem_nhds rfl
    refine hm.congr ?_
    filter_upwards [hN] with y hy
    change y n=x n at hy
    rw [hy]

theorem JumpTree.name_measurable (q : JumpTree) (v : q.full) : Measurable (q.name v) := by
  let _ := q.smallTop
  let _ : BorelSpace q.small.carrier := q.small_borel
  exact (q.name_continuous v).measurable

theorem tape_fresh_request {U : Set NameTape} (hU : IsOpen U) (nU : U.Nonempty)
    (a : NameAlphabet) :
    ∃ n : ℕ, ∃ V : Set NameTape, IsOpen V ∧ V.Nonempty ∧ V⊆U ∧ ∀ x∈V,x n=a := by
  classical
  obtain ⟨x,hx⟩ := nU
  obtain ⟨F,C,hC,hS⟩ := isOpen_pi_iff.mp hU x hx
  obtain ⟨n,hn⟩ := F.exists_notMem
  let y := Function.update x n a
  have hy : y∈(F : Set ℕ).pi C := by
    intro i hi
    change Function.update x n a i ∈ C i
    have hni : i≠n := fun e => hn (e ▸ (show i∈F from hi))
    rw [Function.update_of_ne hni]
    exact (hC i hi).2
  let V := ((F : Set ℕ).pi C)∩{w : NameTape | w n=a}
  have hOpen : IsOpen {w : NameTape | w n=a} := by
    change IsOpen ((fun w : NameTape => w n) ⁻¹' ({a}:Set NameAlphabet))
    exact (isOpen_discrete _).preimage (continuous_apply n)
  have hV : IsOpen V := (isOpen_set_pi F.finite_toSet (fun i hi => (hC i hi).1)).inter hOpen
  exact ⟨n,V,hV,⟨y,hy,by simp [y]⟩,fun _ h => hS h.1,fun _ h => h.2⟩

#print axioms JumpTree.small_forOrdinal
#print axioms JumpTree.injectNat
#print axioms JumpTree.name_measurable
#print axioms tape_fresh_request

end
end InvariantsUniversality.Chapter4.VirtualBaire

namespace InvariantsUniversality.Chapter4.VirtualBaire
open Set Filter Topology MeasureTheory Function
open Chapter4.Interval
noncomputable section
set_option linter.unusedSectionVars false

structure TapeWindow where
  set : Set NameTape
  isOpen : IsOpen set
  nonempty : set.Nonempty

def TapeWindow.whole : TapeWindow := ⟨univ,isOpen_univ,univ_nonempty⟩

def TapeWindow.Holds (U V : TapeWindow) (P : NameTape→NameTape→Prop) : Prop :=
  RectComeager U.set V.set P

theorem TapeWindow.Holds.trim {U V U' V' : TapeWindow} {P : NameTape→NameTape→Prop}
    (h : U.Holds V P) (hU : U'.set⊆U.set) (hV : V'.set⊆V.set) : U'.Holds V' P :=
  RectComeager.trim h hU hV

theorem TapeWindow.Holds.forward {U V : TapeWindow} {P Q : NameTape→NameTape→Prop}
    (h : U.Holds V P) (ht : ∀ x∈U.set,∀ y∈V.set,P x y→Q x y) : U.Holds V Q :=
  RectComeager.forward h ht

theorem TapeWindow.Holds.flip {U V : TapeWindow} {P : NameTape→NameTape→Prop}
    (h : U.Holds V P) : V.Holds U (fun y x => P x y) := RectComeager.flip h

theorem TapeWindow.Holds.all {I : Type*} [Countable I] {U V : TapeWindow}
    {P : I→NameTape→NameTape→Prop} (h : ∀ i,U.Holds V (P i)) :
    U.Holds V (fun x y => ∀ i,P i x y) := RectComeager.all h

theorem TapeWindow.Holds.and {U V : TapeWindow} {P Q : NameTape→NameTape→Prop}
    (h : U.Holds V P) (h' : U.Holds V Q) : U.Holds V (fun x y => P x y ∧ Q x y) := by
  unfold Holds RectComeager at *
  apply (h.union h').mono
  intro z hz
  by_cases hp : P z.1 z.2
  · exact Or.inr ⟨hz.1,fun hq => hz.2 ⟨hp,hq⟩⟩
  · exact Or.inl ⟨hz.1,hp⟩

theorem TapeWindow.Holds.of_all {U V : TapeWindow} {P : NameTape→NameTape→Prop}
    (h : ∀ x∈U.set,∀ y∈V.set,P x y) : U.Holds V P := by
  unfold Holds RectComeager
  apply IsMeagre.empty.mono
  exact fun z hz => False.elim (hz.2 (h z.1 hz.1.1 z.2 hz.1.2))

theorem TapeWindow.Holds.not_both {U V : TapeWindow} {P : NameTape→NameTape→Prop}
    (h : U.Holds V P) (hn : U.Holds V (fun x y => ¬P x y)) : False := by
  have hm := h.and hn
  apply not_isMeagre_of_isOpen (U.isOpen.prod V.isOpen) (U.nonempty.prod V.nonempty)
  unfold Holds RectComeager at hm
  apply hm.mono
  intro z hz
  exact ⟨hz,fun hc => hc.2 hc.1⟩

theorem TapeWindow.Holds.locally (U V : TapeWindow) {P : NameTape→NameTape→Prop}
    (hP : BaireMeasurableSet {z : NameTape×NameTape | P z.1 z.2})
    (localH : ∀ U₀ V₀ : TapeWindow, U₀.set⊆U.set → V₀.set⊆V.set →
      ∃ U₁ V₁ : TapeWindow, U₁.set⊆U₀.set ∧ V₁.set⊆V₀.set ∧ U₁.Holds V₁ P) :
    U.Holds V P := by
  apply rect_generic_of_dense_local U.isOpen V.isOpen hP
  intro U₀ V₀ oU nU oV nV sU sV
  obtain ⟨U₁,V₁,iU,iV,h⟩ := localH ⟨U₀,oU,nU⟩ ⟨V₀,oV,nV⟩ sU sV
  exact ⟨U₁.set,V₁.set,U₁.isOpen,U₁.nonempty,V₁.isOpen,V₁.nonempty,iU,iV,h⟩

theorem TapeWindow.Holds.chooseMatch {I : Type*} [Countable I] (U V : TapeWindow)
    {P : I→NameTape→NameTape→Prop}
    (mP : ∀ i,BaireMeasurableSet {z : NameTape×NameTape | P i z.1 z.2})
    (h : U.Holds V (fun x y => ∃ i,P i x y)) :
    ∃ i, ∃ U' V' : TapeWindow,U'.set⊆U.set ∧ V'.set⊆V.set ∧ U'.Holds V' (P i) := by
  obtain ⟨i,U',V',oU,nU,oV,nV,sU,sV,h'⟩ :=
    some_match_on_subrectangle U.isOpen U.nonempty V.isOpen V.nonempty mP h
  exact ⟨i,⟨U',oU,nU⟩,⟨V',oV,nV⟩,sU,sV,h'⟩

theorem TapeWindow.Holds.comp {U V W : TapeWindow} {P Q R : NameTape→NameTape→Prop}
    (hP : U.Holds V P) (hQ : V.Holds W Q)
    (mR : BaireMeasurableSet {z : NameTape×NameTape | R z.1 z.2})
    (tr : ∀ x y z,P x y → Q y z → R x z) : U.Holds W R :=
  rect_generic_comp U.isOpen V.isOpen V.nonempty W.isOpen mR tr hP hQ

theorem TapeWindow.fresh (U : TapeWindow) (a : NameAlphabet) :
    ∃ n : ℕ, ∃ U' : TapeWindow,U'.set⊆U.set ∧ ∀ x∈U'.set,x n=a := by
  obtain ⟨n,V,oV,nV,hV,h⟩ := tape_fresh_request U.isOpen U.nonempty a
  exact ⟨n,⟨V,oV,nV⟩,hV,h⟩

theorem TapeWindow.freeze (U : TapeWindow) (n : ℕ) :
    ∃ a : NameAlphabet, ∃ U' : TapeWindow,U'.set⊆U.set ∧ ∀ x∈U'.set,x n=a := by
  obtain ⟨x,hx⟩ := U.nonempty
  have ho : IsOpen ((fun y : NameTape => y n) ⁻¹' ({x n}:Set NameAlphabet)) :=
    (isOpen_discrete _).preimage (continuous_apply n)
  let O := U.set∩((fun y : NameTape => y n) ⁻¹' ({x n}:Set NameAlphabet))
  have mem : x∈O := ⟨hx,mem_singleton _⟩
  exact ⟨x n,⟨O,U.isOpen.inter ho,⟨x,mem⟩⟩,inter_subset_left,fun _ h => h.2⟩

def NameMatch (q : JumpTree) (U V : TapeWindow)
    (f g : NameTape→q.small.carrier) : Prop :=
  U.Holds V (fun x y => q.small.rel (f x) (g y))

theorem nameMatch_baire (q : JumpTree) {f g : NameTape→q.small.carrier}
    (mf : Measurable f) (mg : Measurable g) :
    BaireMeasurableSet {z : NameTape×NameTape | q.small.rel (f z.1) (g z.2)} := by
  let _ : MeasurableSpace (NameTape×NameTape) := borel _
  let _ : BorelSpace (NameTape×NameTape) := ⟨rfl⟩
  have mf' : Measurable fun z : NameTape×NameTape => f z.1 :=
    mf.comp (continuous_fst : Continuous (Prod.fst : NameTape×NameTape→NameTape)).measurable
  have mg' : Measurable fun z : NameTape×NameTape => g z.2 :=
    mg.comp (continuous_snd : Continuous (Prod.snd : NameTape×NameTape→NameTape)).measurable
  exact (q.small_rel_borel.preimage (mf'.prodMk mg')).baireMeasurableSet

theorem NameMatch.trim {q : JumpTree} {U V U' V' : TapeWindow} {f g : NameTape→q.small.carrier}
    (h : NameMatch q U V f g) (hU : U'.set⊆U.set) (hV : V'.set⊆V.set) :
    NameMatch q U' V' f g := TapeWindow.Holds.trim h hU hV

theorem NameMatch.symm {q : JumpTree} {U V : TapeWindow} {f g : NameTape→q.small.carrier}
    (h : NameMatch q U V f g) : NameMatch q V U g f :=
  (TapeWindow.Holds.flip h).forward fun _ _ _ _ h' => q.small.equiv.symm h'

theorem NameMatch.trans {q : JumpTree} {U V W : TapeWindow} {f g h : NameTape→q.small.carrier}
    (mf : Measurable f) (mh : Measurable h)
    (hfg : NameMatch q U V f g) (hgh : NameMatch q V W g h) :
    NameMatch q U W f h :=
  TapeWindow.Holds.comp hfg hgh (nameMatch_baire q mf mh) fun _ _ _ k k' => q.small.equiv.trans k k'

def CanonicalSeparation (q : JumpTree) : Prop :=
  (∀ v : q.full, NameMatch q TapeWindow.whole TapeWindow.whole (q.name v) (q.name v)) ∧
  (∀ v w : q.full, v≠w → TapeWindow.whole.Holds TapeWindow.whole
    (fun x y => ¬q.small.rel (q.name v x) (q.name w y)))

theorem step_slot_compare_baire (q : JumpTree) (v w : q.step.full) (i j : ℕ) :
    BaireMeasurableSet {z : NameTape×NameTape | q.small.rel (q.step.name v z.1 i) (q.step.name w z.2 j)} :=
  nameMatch_baire q ((measurable_pi_apply i).comp (q.step.name_measurable v))
    ((measurable_pi_apply j).comp (q.step.name_measurable w))

theorem canonical_step_match (q : JumpTree) (HQ : CanonicalSeparation q) (v : q.step.full) :
    NameMatch q.step TapeWindow.whole TapeWindow.whole (q.step.name v) (q.step.name v) := by
  have h (i : ℕ) : TapeWindow.whole.Holds TapeWindow.whole
      (fun x y => ∃ j : ℕ, q.small.rel (q.step.name v x i) (q.step.name v y j)) := by
    have hm : BaireMeasurableSet {z : NameTape×NameTape | ∃ j : ℕ,
        q.small.rel (q.step.name v z.1 i) (q.step.name v z.2 j)} := by
      rw [show {z : NameTape×NameTape | ∃ j : ℕ,
          q.small.rel (q.step.name v z.1 i) (q.step.name v z.2 j)} =
          ⋃ j : ℕ, {z | q.small.rel (q.step.name v z.1 i) (q.step.name v z.2 j)} by ext z; simp]
      exact .iUnion (fun j => step_slot_compare_baire q v v i j)
    apply TapeWindow.Holds.locally _ _ hm
    intro U V _ _
    obtain ⟨a,U',hU',ha⟩ := U.freeze i
    let b := q.chooseTag v a
    obtain ⟨j,V',hV',hb⟩ := V.fresh ⟨q,b⟩
    refine ⟨U',V',hU',hV',?_⟩
    have h' := (HQ.1 b).trim (subset_univ U'.set) (subset_univ V'.set)
    exact (TapeWindow.Holds.forward h' (fun x hx y hy H => ⟨j,by
      change q.small.rel (q.name (q.chooseTag v (x i)) x) (q.name (q.chooseTag v (y j)) y)
      rw [ha x hx,hb y hy,q.chooseTag_exact v (q.chooseTag_mem v a)]
      exact H⟩))
  have h₁ := TapeWindow.Holds.all h
  have h₂ := h₁.flip
  exact (h₁.and h₂).forward fun _ _ _ _ H =>
    ⟨H.1,fun j => (H.2 j).imp fun _ H' => q.small.equiv.symm H'⟩

theorem canonical_step_mismatch_of_member (q : JumpTree) (HQ : CanonicalSeparation q)
    (v w : q.step.full) {b : q.full} (hb : b∈v.val) (hn : b∉w.val) :
    TapeWindow.whole.Holds TapeWindow.whole
      (fun x y => ¬q.step.small.rel (q.step.name v x) (q.step.name w y)) := by
  apply TapeWindow.Holds.locally _ _ (nameMatch_baire q.step (q.step.name_measurable v) (q.step.name_measurable w)).compl
  intro U V _ _
  obtain ⟨i,U',hU',hVal⟩ := U.fresh ⟨q,b⟩
  refine ⟨U',V,hU',Subset.rfl,?_⟩
  have h (j : ℕ) : U'.Holds V (fun x y => ¬q.small.rel (q.step.name v x i) (q.step.name w y j)) := by
    apply TapeWindow.Holds.locally _ _ (step_slot_compare_baire q v w i j).compl
    intro U₀ V₀ hU₀ hV₀
    obtain ⟨a,V₁,hV₁,ha⟩ := V₀.freeze j
    let c := q.chooseTag w a
    have hc : b≠c := fun e => hn (e.symm ▸ q.chooseTag_mem w a)
    refine ⟨U₀,V₁,Subset.rfl,hV₁,?_⟩
    exact ((HQ.2 b c hc).trim (subset_univ U₀.set) (subset_univ V₁.set)).forward fun x hx y hy H => by
      change ¬q.small.rel (q.name (q.chooseTag v (x i)) x) (q.name (q.chooseTag w (y j)) y)
      rw [hVal x (hU₀ hx),ha y hy,q.chooseTag_exact v hb]
      exact H
  exact (TapeWindow.Holds.all h).forward fun _ _ _ _ H hc =>
    let ⟨j,e⟩ := hc.1 i
    H j e

theorem canonical_separation (q : JumpTree) : CanonicalSeparation q := by
  induction q with
  | real =>
    constructor
    · exact fun v => TapeWindow.Holds.of_all fun _ _ _ _ => Eq.refl v
    · exact fun _ _ h => TapeWindow.Holds.of_all fun _ _ _ _ => h
  | step q ih =>
    refine ⟨canonical_step_match q ih,fun v w h => ?_⟩
    by_cases hn : ∃ b,b∈v.val ∧ b∉w.val
    · obtain ⟨b,hb,hw⟩ := hn
      exact canonical_step_mismatch_of_member q ih v w hb hw
    · have hn' : ∃ b,b∈w.val ∧ b∉v.val := by
        by_contra! H
        apply h
        apply Subtype.ext
        exact le_antisymm (fun b hb => not_not.mp fun hw => hn ⟨b,hb,hw⟩) H
      obtain ⟨b,hb,hv⟩ := hn'
      exact (canonical_step_mismatch_of_member q ih w v hb hv).flip.forward fun _ _ _ _ h' h'' =>
        h' (q.step.small.equiv.symm h'')
  | limit f ih =>
    constructor
    · intro v
      exact TapeWindow.Holds.all fun n => (ih n).1 (v n)
    · intro v w h
      have hN : ∃ n,v n≠w n := by
        by_contra! hEq
        exact h (funext hEq)
      obtain ⟨n,hn⟩ := hN
      exact ((ih n).2 (v n) (w n) hn).forward fun _ _ _ _ h' h'' => h' (h'' n)

#print axioms canonical_separation

end
end InvariantsUniversality.Chapter4.VirtualBaire

namespace InvariantsUniversality.Chapter4.VirtualBaire
open Set Filter Topology MeasureTheory Function
open Chapter4.Interval
noncomputable section
set_option linter.unusedSectionVars false

theorem tapePair_baire_eq {A : Type*} [MeasurableSpace A] [MeasurableEq A]
    {f g : NameTape→A} (mf : Measurable f) (mg : Measurable g) :
    BaireMeasurableSet {z : NameTape×NameTape | f z.1=g z.2} := by
  let _ : MeasurableSpace (NameTape×NameTape) := borel _
  let _ : BorelSpace (NameTape×NameTape) := ⟨rfl⟩
  have mf' : Measurable fun z : NameTape×NameTape => f z.1 :=
    mf.comp (continuous_fst : Continuous (Prod.fst : NameTape×NameTape→NameTape)).measurable
  have mg' : Measurable fun z : NameTape×NameTape => g z.2 :=
    mg.comp (continuous_snd : Continuous (Prod.snd : NameTape×NameTape→NameTape)).measurable
  exact (measurableSet_eq_fun mf' mg').baireMeasurableSet

theorem tapePair_baire_exists {I : Type*} [Countable I]
    {P : I→NameTape→NameTape→Prop}
    (mP : ∀ i,BaireMeasurableSet {z : NameTape×NameTape | P i z.1 z.2}) :
    BaireMeasurableSet {z : NameTape×NameTape | ∃ i,P i z.1 z.2} := by
  rw [show {z : NameTape×NameTape | ∃ i,P i z.1 z.2} =
      ⋃ i,{z : NameTape×NameTape | P i z.1 z.2} by ext z; simp]
  exact .iUnion mP

/-- Any two generic views on a nonempty open rectangle have one common full value. -/
def NamePinning (q : JumpTree) : Prop :=
  ∀ (U V : TapeWindow) (f g : NameTape→q.small.carrier),
    Measurable f → Measurable g → NameMatch q U V f g →
    ∃ v : q.full, NameMatch q U TapeWindow.whole f (q.name v) ∧
      NameMatch q V TapeWindow.whole g (q.name v)

theorem real_name_pinning : NamePinning .real := by
  intro U V f g mf mg h
  have hBit (n : ℕ) :
      ∃ b : Bool, U.Holds TapeWindow.whole (fun x _ => f x n=b) ∧
        V.Holds TapeWindow.whole (fun y _ => g y n=b) := by
    let f₀ := fun x => f x n
    let g₀ := fun y => g y n
    have mF : Measurable f₀ := (measurable_pi_apply n).comp mf
    have mG : Measurable g₀ := (measurable_pi_apply n).comp mg
    have Q : U.Holds V (fun x y => f₀ x=g₀ y) :=
      TapeWindow.Holds.forward h fun _ _ _ _ h' => congrFun h' n
    have Q' : U.Holds V (fun x _ => ∃ b : Bool,f₀ x=b) :=
      TapeWindow.Holds.of_all fun x _ _ _ => ⟨f₀ x,rfl⟩
    obtain ⟨b,U',V',sU,_,F₀⟩ := TapeWindow.Holds.chooseMatch U V
      (P:=fun b x _ => f₀ x=b) (fun _ => tapePair_baire_eq mF measurable_const) Q'
    have G₀ : V.Holds V' (fun y _ => g₀ y=b) :=
      ((Q.trim sU Subset.rfl).flip).comp F₀
        (tapePair_baire_eq mG measurable_const) (fun _ _ _ e hB => e.symm.trans hB)
    have G : V.Holds TapeWindow.whole (fun y _ => g₀ y=b) :=
      G₀.comp (Q:=fun _ _ => True) (TapeWindow.Holds.of_all fun _ _ _ _ => trivial)
        (tapePair_baire_eq mG measurable_const) (fun _ _ _ hB _ => hB)
    exact ⟨b,Q.comp G (tapePair_baire_eq mF measurable_const) (fun _ _ _ e hB => e.trans hB),G⟩
  choose v hf hg using hBit
  refine ⟨v, ?_, ?_⟩
  · exact (TapeWindow.Holds.all hf).forward fun _ _ _ _ k => funext k
  · exact (TapeWindow.Holds.all hg).forward fun _ _ _ _ k => funext k

theorem two_names_slot (q : JumpTree) {U V : TapeWindow}
    {f g : NameTape→q.step.small.carrier} (mf : Measurable f) (mg : Measurable g)
    (h : NameMatch q.step U V f g) (i : ℕ) :
    ∃ j, ∃ U' V' : TapeWindow,U'.set⊆U.set ∧ V'.set⊆V.set ∧
      NameMatch q U' V' (fun x => f x i) (fun y => g y j) := by
  apply TapeWindow.Holds.chooseMatch U V (P:=fun j x y => q.small.rel (f x i) (g y j))
  · exact fun j => nameMatch_baire q ((measurable_pi_apply i).comp mf) ((measurable_pi_apply j).comp mg)
  · exact TapeWindow.Holds.forward h (fun _ _ _ _ h' => h'.1 i)

theorem two_names_slot_reverse (q : JumpTree) {U V : TapeWindow}
    {f g : NameTape→q.step.small.carrier} (mf : Measurable f) (mg : Measurable g)
    (h : NameMatch q.step U V f g) (j : ℕ) :
    ∃ i, ∃ U' V' : TapeWindow,U'.set⊆U.set ∧ V'.set⊆V.set ∧
      NameMatch q U' V' (fun x => f x i) (fun y => g y j) := by
  obtain ⟨i,V',U',sv,su,h⟩ := two_names_slot q mg mf h.symm j
  exact ⟨i,U',V',su,sv,h.symm⟩

def commonChildren (q : JumpTree) (U V : TapeWindow) (f g : NameTape→q.step.small.carrier) : Set q.full :=
  {b | ∃ i j : ℕ, ∃ U' V' : TapeWindow,U'.set⊆U.set ∧ V'.set⊆V.set ∧
    NameMatch q U' TapeWindow.whole (fun x => f x i) (q.name b) ∧
    NameMatch q V' TapeWindow.whole (fun x => g x j) (q.name b)}

theorem commonChildren_swap (q : JumpTree) (U V : TapeWindow) (f g : NameTape→q.step.small.carrier) :
    commonChildren q U V f g = commonChildren q V U g f := by
  ext b
  constructor
  · rintro ⟨i,j,U',V',su,sv,hf,hg⟩
    exact ⟨j,i,V',U',sv,su,hg,hf⟩
  · rintro ⟨j,i,V',U',sv,su,hg,hf⟩
    exact ⟨i,j,U',V',su,sv,hf,hg⟩

theorem commonChildren_nonempty (q : JumpTree) (IH : NamePinning q) {U V : TapeWindow}
    {f g : NameTape→q.step.small.carrier} (mf : Measurable f) (mg : Measurable g)
    (h : NameMatch q.step U V f g) :
    (commonChildren q U V f g).Nonempty := by
  obtain ⟨j,U',V',su,sv,hh⟩ := two_names_slot q mf mg h 0
  obtain ⟨b,hf,hg⟩ := IH U' V' _ _ ((measurable_pi_apply 0).comp mf) ((measurable_pi_apply j).comp mg) hh
  exact ⟨b,0,j,U',V',su,sv,hf,hg⟩

theorem name_pins_commonChildren_left (q : JumpTree) (IH : NamePinning q) {U V : TapeWindow}
    {f g : NameTape→q.step.small.carrier} (mf : Measurable f) (mg : Measurable g)
    (h : NameMatch q.step U V f g) (W : q.step.full)
    (eW : W.val=commonChildren q U V f g) :
    NameMatch q.step U TapeWindow.whole f (q.step.name W) := by
  have mF (i : ℕ) : Measurable (fun x => f x i) := (measurable_pi_apply i).comp mf
  have mG (j : ℕ) : Measurable (fun x => g x j) := (measurable_pi_apply j).comp mg
  have mW (j : ℕ) : Measurable (fun x => q.step.name W x j) :=
    (measurable_pi_apply j).comp (q.step.name_measurable W)
  have left (i : ℕ) : U.Holds TapeWindow.whole
      (fun x y => ∃ j : ℕ,q.small.rel (f x i) (q.step.name W y j)) := by
    apply TapeWindow.Holds.locally _ _ (tapePair_baire_exists (I:=ℕ) (P:=fun j x y => q.small.rel (f x i) (q.step.name W y j))
      (fun j => nameMatch_baire q (mF i) (mW j)))
    intro U₀ V₀ su _
    obtain ⟨j,U₁,V₁,su₁,sv₁,h₁⟩ := two_names_slot q mf mg (h.trim su Subset.rfl) i
    obtain ⟨b,Hf,Hg⟩ := IH U₁ V₁ _ _ (mF i) (mG j) h₁
    have hb : b∈W.val := by rw [eW]; exact ⟨i,j,U₁,V₁,su₁.trans su,sv₁,Hf,Hg⟩
    obtain ⟨k,V₂,sv₂,hV₂⟩ := V₀.fresh ⟨q,b⟩
    refine ⟨U₁,V₂,su₁,sv₂,?_⟩
    exact (TapeWindow.Holds.forward (Hf.trim Subset.rfl (subset_univ V₂.set))
      (fun x _ y hy H => ⟨k,by
        change q.small.rel (f x i) (q.name (q.chooseTag W (y k)) y)
        rw [hV₂ y hy,q.chooseTag_exact W hb]
        exact H⟩))
  have right (j : ℕ) : U.Holds TapeWindow.whole
      (fun x y => ∃ i : ℕ,q.small.rel (f x i) (q.step.name W y j)) := by
    apply TapeWindow.Holds.locally _ _ (tapePair_baire_exists (I:=ℕ) (P:=fun i x y => q.small.rel (f x i) (q.step.name W y j))
      (fun i => nameMatch_baire q (mF i) (mW j)))
    intro U₀ V₀ su _
    obtain ⟨a,V₁,sv₁,hV₁⟩ := V₀.freeze j
    let b := q.chooseTag W a
    have hb : b∈commonChildren q U V f g := eW ▸ q.chooseTag_mem W a
    obtain ⟨_,j',_,V₂,_,sv₂,_,H⟩ := hb
    obtain ⟨i,U₁,V₃,su₁,sv₃,H₁⟩ := two_names_slot_reverse q mf mg (h.trim su sv₂) j'
    have Hf : NameMatch q U₁ TapeWindow.whole (fun x => f x i) (q.name b) :=
      H₁.trans (mF i) (q.name_measurable b) (H.trim sv₃ Subset.rfl)
    refine ⟨U₁,V₁,su₁,sv₁,?_⟩
    exact (TapeWindow.Holds.forward (Hf.trim Subset.rfl (subset_univ V₁.set))
      (fun x _ y hy H' => ⟨i,by
        change q.small.rel (f x i) (q.name (q.chooseTag W (y j)) y)
        rw [hV₁ y hy]; exact H'⟩))
  exact (TapeWindow.Holds.all left).and (TapeWindow.Holds.all right)

theorem tree_name_pinning (q : JumpTree) : NamePinning q := by
  induction q with
  | real => exact real_name_pinning
  | step q ih =>
    intro U V f g mf mg h
    let W : q.step.full := ⟨commonChildren q U V f g,commonChildren_nonempty q ih mf mg h⟩
    exact ⟨W,name_pins_commonChildren_left q ih mf mg h W rfl,
      name_pins_commonChildren_left q ih mg mf h.symm W (commonChildren_swap q U V f g)⟩
  | limit f ih =>
    intro U V g h mg mh H
    have hs (n : ℕ) : ∃ v : (f n).full,
        NameMatch (f n) U TapeWindow.whole (fun x => g x n) ((f n).name v) ∧
        NameMatch (f n) V TapeWindow.whole (fun y => h y n) ((f n).name v) :=
      ih n U V _ _ ((measurable_pi_apply n).comp mg) ((measurable_pi_apply n).comp mh)
        (TapeWindow.Holds.forward H fun _ _ _ _ h' => h' n)
    choose v H₁ H₂ using hs
    exact ⟨v,TapeWindow.Holds.all H₁,TapeWindow.Holds.all H₂⟩

#print axioms tree_name_pinning

end
end InvariantsUniversality.Chapter4.VirtualBaire

namespace InvariantsUniversality.Chapter4.VirtualBaire
open Set Filter Topology MeasureTheory Function Order Ordinal
open Chapter4.Interval
noncomputable section

theorem embed_nonempty_powerset {A : Type*} (e : ℕ↪A) :
    Nonempty (Set A ↪ {S : Set A // S.Nonempty}) := by
  classical
  let j (x : A) : A :=
    if h : ∃ n,e n=x then e (h.choose+1) else x
  have shift (n : ℕ) : j (e n)=e (n+1) := by
    have h : ∃ k,e k=e n := ⟨n,rfl⟩
    unfold j
    rw [dite_eq_left h,e.injective h.choose_spec]
  have keep (x : A) (h : x∉range e) : j x=x := by
    change ¬(∃ n,e n=x) at h
    unfold j
    rw [dite_eq_right h]
  have hi : Injective j := by
    intro x y hxy
    by_cases hx : x∈range e
    · obtain ⟨i,rfl⟩ := hx
      by_cases hy : y∈range e
      · obtain ⟨k,rfl⟩ := hy
        rw [shift,shift] at hxy
        obtain h := Nat.succ.inj (e.injective hxy)
        rw [h]
      · rw [shift,keep y hy] at hxy
        exact (hy ⟨i+1,hxy⟩).elim
    · by_cases hy : y∈range e
      · obtain ⟨k,rfl⟩ := hy
        rw [keep x hx,shift] at hxy
        exact (hx ⟨k+1,hxy.symm⟩).elim
      · rwa [keep x hx,keep y hy] at hxy
  have hmiss (x : A) : j x≠e 0 := by
    by_cases hx : x∈range e
    · obtain ⟨n,rfl⟩ := hx
      rw [shift]
      exact fun h => Nat.succ_ne_zero n (e.injective h)
    · rw [keep x hx]
      exact fun h => hx ⟨0,h.symm⟩
  let k (S : Set A) : {S : Set A // S.Nonempty} :=
    ⟨insert (e 0) (j '' S),⟨e 0,mem_insert _ _⟩⟩
  have read (S : Set A) (x : A) : j x∈(k S).val ↔ x∈S := by
    change j x∈insert (e 0) (j '' S) ↔ x∈S
    rw [mem_insert_iff,or_iff_right (hmiss x),hi.mem_set_image]
  refine ⟨⟨k,?_⟩⟩
  intro S T H
  ext x
  exact (read S x).symm.trans (H ▸ read T x)

theorem no_injection_nonempty_powerset {A : Type*} (e : ℕ↪A) (k : {S : Set A // S.Nonempty}→A) :
    ¬Injective k := by
  intro h
  obtain ⟨g⟩ := embed_nonempty_powerset e
  exact cantor_injective (k ∘ g) (h.comp g.injective)

theorem jump_not_reduces_small (q : JumpTree) :
    ¬ Reduces q.step.small q.small := by
  intro h
  obtain ⟨f,mf,rf⟩ := h
  let φ (v : q.step.full) := f ∘ q.step.name v
  have mφ (v : q.step.full) : Measurable (φ v) := mf.comp (q.step.name_measurable v)
  have compare_v (v : q.step.full) :
      NameMatch q TapeWindow.whole TapeWindow.whole (φ v) (φ v) :=
    TapeWindow.Holds.forward ((canonical_separation q.step).1 v)
      (fun x _ y _ H => (rf _ _).mp H)
  have hc (v : q.step.full) :
      ∃ b : q.full,NameMatch q TapeWindow.whole TapeWindow.whole (φ v) (q.name b) :=
    (tree_name_pinning q TapeWindow.whole TapeWindow.whole (φ v) (φ v) (mφ v) (mφ v) (compare_v v)).imp
      (fun _ h => h.1)
  choose k hk using hc
  apply no_injection_nonempty_powerset q.injectNat k
  intro v w he
  by_contra hn
  have hW : NameMatch q TapeWindow.whole TapeWindow.whole (φ w) (q.name (k v)) := by
    rw [he]
    exact hk w
  have hC := (hk v).trans (mφ v) (mφ w) hW.symm
  have hs : NameMatch q.step TapeWindow.whole TapeWindow.whole (q.step.name v) (q.step.name w) :=
    TapeWindow.Holds.forward hC (fun x _ y _ H => (rf _ _).mpr H)
  exact TapeWindow.Holds.not_both hs ((canonical_separation q.step).2 v w hn)

/-- Exact classical Friedman–Stanley successor strictness, on the very same
    chosen cofinal ladder codes as Chapter 4. No forcing or model axiom. -/
theorem fs_successor_not_reduces (L : LadderSystem.{u}) (s : Ordinal.{u}) :
    ¬ Reduces (FS L (s+1)) (FS L s) := by
  let q := JumpTree.forOrdinal L s
  have he : q.small=FS L s := JumpTree.small_forOrdinal L s
  rw [fs_add_one,← he]
  exact jump_not_reduces_small q

/-- Full countable-ordinal hierarchy strictness for the literal FS codes. -/
theorem fs_strict_of_lt (L : LadderSystem.{u}) {s t : Ordinal.{u}}
    (hc : Countable (Iio t)) (h : s<t) :
    ¬ Reduces (FS L t) (FS L s) := by
  intro h'
  have hs : s+1≤t := by simpa only [succ_eq_add_one] using Order.succ_le_of_lt h
  have hu : Reduces (FS L (s+1)) (FS L t) := fsMono L t hc _ hs
  exact fs_successor_not_reduces L s (hu.trans h')

#print axioms no_injection_nonempty_powerset
#print axioms jump_not_reduces_small
#print axioms fs_successor_not_reduces
#print axioms fs_strict_of_lt

end
end InvariantsUniversality.Chapter4.VirtualBaire
