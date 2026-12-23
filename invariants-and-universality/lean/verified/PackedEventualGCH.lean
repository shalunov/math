import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Finset.Max
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function
open scoped FirstOrder

universe u v w q t
variable {L : Language.{u,v}} {D : Type w}

structure Clause (L : Language.{u,v}) (D : Type w) where
  vars : Finset D
  formula : L.Formula vars

def Clause.Holds {M : Type q} [L.Structure M] (c : Clause L D) (a : D → M) : Prop :=
  c.formula.Realize (fun x => a x.val)

theorem Clause.holds_congr {M : Type q} [L.Structure M] (c : Clause L D) {a b : D → M}
    (h : ∀ x ∈ c.vars, a x = b x) :
    c.Holds a ↔ c.Holds b := by
  unfold Clause.Holds
  rw [show (fun x : c.vars => a x.val) = fun x : c.vars => b x.val from
    funext fun x => h x.val x.property]

noncomputable def Clause.merge (a b : Clause L D) : Clause L D := by
  classical
  refine ⟨a.vars ∪ b.vars,?_⟩
  exact a.formula.relabel (fun x => ⟨x.val,Finset.mem_union_left _ x.property⟩) ⊓
    b.formula.relabel (fun x => ⟨x.val,Finset.mem_union_right _ x.property⟩)

theorem Clause.merge_vars (a b : Clause L D) :
    ((a.merge b).vars : Set D) = (↑a.vars : Set D) ∪ ↑b.vars := by
  classical
  simp [Clause.merge]

theorem Clause.merge_holds {M : Type q} [L.Structure M] (a b : Clause L D) (w : D → M) :
    (a.merge b).Holds w ↔ a.Holds w ∧ b.Holds w := by
  classical
  unfold Clause.Holds Clause.merge
  rw [Formula.realize_inf,Formula.realize_relabel,Formula.realize_relabel]
  rfl

noncomputable def Clause.splitAlong (c : Clause L D) (s : Finset D) :
    c.vars → s ⊕ {x : c.vars // x.val ∉ s} := by
  classical
  exact fun x => if h : x.val ∈ s then Sum.inl ⟨x.val,h⟩ else Sum.inr ⟨x,h⟩

noncomputable def Clause.project (c : Clause L D) (s : Finset D) :
    Clause L D := by
  classical
  exact ⟨s,(c.formula.relabel (c.splitAlong s)).iExs {x : c.vars // x.val ∉ s}⟩

theorem Clause.project_vars (c : Clause L D) (s : Finset D) : (c.project s).vars = s := rfl

theorem Clause.project_holds {M : Type q} [L.Structure M] (c : Clause L D) (s : Finset D)
    (a : D → M) :
    (c.project s).Holds a ↔ ∃ b : D → M, c.Holds b ∧
      ∀ x ∉ (↑c.vars : Set D) \ ↑s, b x = a x := by
  classical
  unfold Clause.Holds Clause.project
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨p,hp⟩
    let b (x : D) := if h : x ∈ (↑c.vars : Set D) \ ↑s then p ⟨⟨x,h.1⟩,h.2⟩ else a x
    refine ⟨b,?_,fun x hx => dite_eq_right hx⟩
    have hp' := Formula.realize_relabel.mp hp
    convert hp' using 1
    funext x
    by_cases h : x.val ∈ s
    · have h' : x.val ∉ (↑c.vars : Set D) \ ↑s := fun he => he.2 h
      simp [b,h',Clause.splitAlong,h,Function.comp_def]
    · have h' : x.val ∈ (↑c.vars : Set D) \ ↑s := ⟨x.property,h⟩
      simp [b,h',Clause.splitAlong,h,Function.comp_def]
  · rintro ⟨b,hb,he⟩
    refine ⟨fun x => b x.val.val,Formula.realize_relabel.mpr ?_⟩
    convert hb using 1
    funext x
    by_cases h : x.val ∈ s
    · have hh := he x.val (fun hm => hm.2 h)
      simpa [Clause.splitAlong,h,Function.comp_def] using hh.symm
    · simp [Clause.splitAlong,h,Function.comp_def]

def Clause.sentence (c : Clause L D) : L[[D]].Sentence :=
  Formula.equivSentence (c.formula.relabel Subtype.val)

theorem Clause.realize_sentence {M : Type q} [L.Structure M] (c : Clause L D) (a : D → M) :
    letI := constantsOn.structure a
    M ⊨ c.sentence ↔ c.Holds a := by
  letI := constantsOn.structure a
  have h := Formula.realize_equivSentence_symm M c.sentence a
  exact h.symm.trans (by simpa only [Clause.sentence,Equiv.symm_apply_apply,Clause.Holds,Function.comp_def] using
    (Formula.realize_relabel (φ := c.formula) (g := Subtype.val) (v := a)))

end InvariantsUniversality.ModelHistory




namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function
open scoped FirstOrder
universe u r
variable {L : Language.{u,u}} {D M₀ : Type u} {R : Type r} [L.Structure M₀]

structure Family (L : Language.{u,u}) (M₀ : Type u) [L.Structure M₀] (R : Type r) (D : Type u) where
  model : R → (L.completeTheory M₀).ModelType.{u,u,u}
  visible : R → Set D
  value : (i : R) → D → model i

namespace Family

variable (F : Family L M₀ R D)

def AgreeOn (s : Finset D) (i j : R) : Prop :=
  ∀ c : Clause L D, c.vars = s → (c.Holds (F.value i) ↔ c.Holds (F.value j))

/-- Finite intersection condition genuinely supplied by choosing the
last-born common name in a history; it mentions actual formula truth. -/
def Amalgamates : Prop :=
  ∀ (i : R) (rows : List R) (s : Finset D), s.Nonempty →
    (∀ x ∈ s, x ∈ F.visible i ∧ ∃ j ∈ rows, x ∈ F.visible j) →
    ∃ j ∈ rows, (↑s : Set D) ⊆ F.visible j ∧ F.AgreeOn s i j

structure RowClause where
  row : R
  clause : Clause L D
  visible : (↑clause.vars : Set D) ⊆ F.visible row
  trueHere : clause.Holds (F.value row)

noncomputable def usedNames (rows : List F.RowClause) : Finset D := by
  classical
  exact rows.foldr (fun c s => c.clause.vars ∪ s) ∅

theorem mem_usedNames {rows : List F.RowClause} (x : D) :
    x ∈ F.usedNames rows ↔ ∃ c ∈ rows, x ∈ c.clause.vars := by
  classical
  induction rows with
  | nil => simp [usedNames]
  | cons a l ih =>
    rw [show F.usedNames (a::l) = a.clause.vars ∪ F.usedNames l from rfl]
    simp [ih,or_and_right,exists_or]

noncomputable def RowClause.add (c : F.RowClause) (p : Clause L D)
    (hvisible : (↑p.vars : Set D) ⊆ F.visible c.row)
    (hp : p.Holds (F.value c.row)) : F.RowClause :=
  ⟨c.row,c.clause.merge p,by
      rw [Clause.merge_vars]
      exact union_subset c.visible hvisible,
    (Clause.merge_holds _ _ _).mpr ⟨c.trueHere,hp⟩⟩

theorem emptyClause_transfer (i : R) (c : Clause L D)
    (he : c.vars = ∅) (hc : c.Holds (F.value i)) (a : D → M₀) :
    c.Holds a := by
  let f (x : c.vars) : Empty := by
    let y : D := x.val
    have hx : y ∈ c.vars := x.property
    have hye : y ∈ (∅ : Finset D) := he ▸ hx
    exact (Finset.notMem_empty _ hye).elim
  let φ : L.Sentence := c.formula.relabel f
  have hC : F.model i ⊨ φ := by
    apply Formula.realize_relabel.mpr
    have heq : (default : Empty → F.model i) ∘ f = fun x => F.value i x.val :=
      funext fun x => (f x).elim
    rw [heq]
    exact hc
  have hBase : M₀ ⊨ φ := (realize_iff_of_model_completeTheory M₀ (F.model i) φ).mp hC
  have hT := Formula.realize_relabel.mp hBase
  have heq : (default : Empty → M₀) ∘ f = fun x => a x.val := funext fun x => (f x).elim
  rw [heq] at hT
  exact hT

theorem transfer_survivors (c : F.RowClause) (l : List F.RowClause)
    (S : Finset D) (hS : (↑S : Set D) = ↑c.clause.vars ∩ ↑(F.usedNames l))
    {a b : D → M₀}
    (hb : ∀ x ∉ (↑c.clause.vars : Set D) \ ↑S, b x = a x)
    (ha : ∀ p ∈ l, p.clause.Holds a) :
    ∀ p ∈ l, p.clause.Holds b := by
  intro p hp
  refine (p.clause.holds_congr fun x hx => hb x ?_).mpr (ha p hp)
  rintro ⟨hx',hn⟩
  apply hn
  rw [hS]
  exact ⟨hx',(F.mem_usedNames x).mpr ⟨p,hp,hx⟩⟩

/-- The shared-constant elimination proves actual simultaneous finite
realizability in the base model. May enlarge one surviving formula, but
strictly decreases the number of listed row clauses. -/
theorem finite_history_realizes [Nonempty M₀] (hF : F.Amalgamates) (l : List F.RowClause) :
    ∃ a : D → M₀, ∀ c ∈ l, c.clause.Holds a := by
  classical
  have core : ∀ n (l : List F.RowClause), l.length = n →
      ∃ a : D → M₀, ∀ c ∈ l, c.clause.Holds a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro rows hn
      cases rows with
      | nil => exact ⟨fun _ => Classical.choice inferInstance,by simp⟩
      | cons c l =>
        let S := c.clause.vars ∩ F.usedNames l
        have hS : (↑S : Set D) = ↑c.clause.vars ∩ ↑(F.usedNames l) := by simp [S]
        let p := c.clause.project S
        have hp : p.Holds (F.value c.row) :=
          (c.clause.project_holds S _).mpr ⟨F.value c.row,c.trueHere,fun _ _ => rfl⟩
        have hlt : l.length < n := by
          rw [← hn,List.length_cons]
          exact Nat.lt_succ_self _
        have help (a : D → M₀) (hm : ∀ d ∈ l, d.clause.Holds a) (ha : p.Holds a) :
            ∃ a : D → M₀, ∀ d ∈ c::l, d.clause.Holds a := by
          obtain ⟨b,hb,hc⟩ := (c.clause.project_holds S a).mp ha
          exact ⟨b,fun d hd => (List.mem_cons.mp hd).elim (fun e => e.symm ▸ hb)
            (F.transfer_survivors c l S hS hc hm d)⟩
        by_cases hEmpty : S = ∅
        · obtain ⟨a,ha⟩ := ih l.length hlt l rfl
          exact help a ha (F.emptyClause_transfer c.row p hEmpty hp a)
        · have hnon : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
          have hs (x : D) (hx : x ∈ S) :
              x ∈ F.visible c.row ∧ ∃ j ∈ l.map RowClause.row, x ∈ F.visible j := by
            have hx' : x ∈ (↑S : Set D) := hx
            rw [hS] at hx'
            obtain ⟨r,hr,hxr⟩ := (F.mem_usedNames x).mp hx'.2
            exact ⟨c.visible hx'.1,r.row,List.mem_map.mpr ⟨r,hr,rfl⟩,r.visible hxr⟩
          obtain ⟨j,hj,hvis,hAgree⟩ := hF c.row (l.map RowClause.row) S hnon hs
          obtain ⟨r,hr,hrow⟩ := List.mem_map.mp hj
          have hpj : p.Holds (F.value j) := (hAgree p rfl).mp hp
          let mod (d : F.RowClause) : F.RowClause :=
            if hd : d.row = j then RowClause.add F d p (by rw [hd]; exact hvis) (by rw [hd]; exact hpj) else d
          have hmLen : (l.map mod).length < n := by simpa only [List.length_map] using hlt
          obtain ⟨a,ha⟩ := ih (l.map mod).length hmLen (l.map mod) rfl
          have hTake (d : F.RowClause) (hd : d ∈ l) : (mod d).clause.Holds a :=
            ha (mod d) (List.mem_map.mpr ⟨d,hd,rfl⟩)
          have hj' : (r.clause.merge p).Holds a := by
            simpa only [mod,dite_eq_left hrow,RowClause.add] using hTake r hr
          refine help a (fun d hd => ?_) ((Clause.merge_holds _ _ _).mp hj').2
          have hx := hTake d hd
          by_cases he : d.row = j
          · exact ((Clause.merge_holds d.clause p a).mp (by
              simpa only [mod,dite_eq_left he,RowClause.add] using hx)).1
          · simpa only [mod,dite_eq_right he] using hx
  exact core l.length l rfl

end Family
end InvariantsUniversality.ModelHistory



namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
universe u r
variable {L : Language.{u,u}} {D M₀ : Type u} {R : Type r} [L.Structure M₀]
namespace Family
variable (F : Family L M₀ R D)

def baseTheory (_F : Family L M₀ R D) : L[[D]].Theory :=
  (L.lhomWithConstants D).onTheory (L.completeTheory M₀)

def historyTheory : L[[D]].Theory :=
  F.baseTheory ∪ range (fun c : F.RowClause => c.clause.sentence)

theorem finiteCover (K : Finset L[[D]].Sentence) (hK : (↑K : Set L[[D]].Sentence) ⊆ F.historyTheory) :
    ∃ l : List F.RowClause, ∀ φ ∈ K, φ ∈ F.baseTheory ∨
      ∃ c ∈ l, c.clause.sentence = φ := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | insert φ K hφ ih =>
    obtain ⟨l,hl⟩ := ih fun p hp => hK (Finset.mem_insert_of_mem hp)
    rcases hK (Finset.mem_insert_self φ K) with hBase | ⟨d,hd⟩
    · exact ⟨l,fun p hp => (Finset.mem_insert.mp hp).elim (fun he => Or.inl (he.symm ▸ hBase)) (hl p)⟩
    · refine ⟨d::l,fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | he
      · exact Or.inr ⟨d,List.mem_cons_self,hd⟩
      · rcases hl p he with hh | ⟨e,hem,her⟩
        · exact Or.inl hh
        · exact Or.inr ⟨e,List.mem_cons_of_mem d hem,her⟩

theorem historyTheory_satisfiable [Nonempty M₀] (hF : F.Amalgamates) :
    F.historyTheory.IsSatisfiable := by
  apply Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro K hK
  obtain ⟨l,hl⟩ := F.finiteCover K hK
  obtain ⟨a,ha⟩ := F.finite_history_realizes hF l
  letI := constantsOn.structure a
  letI : L[[D]].Structure M₀ := L.withConstantsStructure D
  have hM : M₀ ⊨ (K : L[[D]].Theory) := by
    constructor
    intro φ hφ
    rcases hl φ hφ with hb | ⟨d,hd,rfl⟩
    · obtain ⟨ψ,hψ,he⟩ := hb
      rw [← he]
      exact (LHom.realize_onSentence M₀ (L.lhomWithConstants D) ψ).mpr hψ
    · exact (d.clause.realize_sentence a).mpr (ha d hd)
  exact Theory.Model.isSatisfiable M₀

theorem smallHistoryModel [Nonempty M₀] (hF : F.Amalgamates) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hL : L.card ≤ κ) (hD : #D ≤ κ) :
    ∃ N : F.historyTheory.ModelType.{u,u,u}, #N ≤ κ := by
  classical
  let N := (F.historyTheory_satisfiable hF).some
  by_cases h : #N ≤ κ
  · exact ⟨N,h⟩
  · have hN : κ ≤ #N := (lt_of_not_ge h).le
    have hLang : (L[[D]]).card ≤ κ := by
      rw [card_withConstants,Cardinal.lift_id,Cardinal.lift_id]
      exact (add_le_add hL hD).trans_eq (by simpa only [max_self] using
        (Cardinal.add_eq_max hκ : κ+κ = max κ κ))
    obtain ⟨S,_,hS⟩ := exists_elementarySubstructure_card_eq L[[D]] (M := N)
      ∅ κ hκ (by simp) (by simpa only [Cardinal.lift_id] using hLang)
        (by simpa only [Cardinal.lift_id] using hN)
    refine ⟨S.toModel F.historyTheory,?_⟩
    change #S ≤ κ
    simpa only [Cardinal.lift_id] using hS.le

theorem history_realizes_of_model (N : F.historyTheory.ModelType.{u,u,u}) :
    letI : L.Structure N := (L.lhomWithConstants D).reduct N
    ∀ c : F.RowClause, c.clause.Holds (fun d => (L.con d : N)) := by
  letI : L.Structure N := (L.lhomWithConstants D).reduct N
  letI : (L.lhomWithConstants D).IsExpansionOn N := inferInstance
  intro c
  have h : N ⊨ c.clause.sentence :=
    Theory.realize_sentence_of_mem _ (show c.clause.sentence ∈ F.historyTheory from Or.inr (mem_range_self _))
  exact Formula.realize_relabel.mp ((Formula.realize_equivSentence N _).mp h)

end Family
end InvariantsUniversality.ModelHistory




namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal

universe u r
variable {L : Language.{u,u}} {W M₀ : Type u} {R : Type r} [L.Structure M₀] [LinearOrder W]

abbrev SingletonName (L : Language.{u,u}) (W : Type u) [LinearOrder W] :=
  (i : W) × Set (L.Formula (Iic i))

variable (M : R → (L.completeTheory M₀).ModelType.{u,u,u})
variable (v : (r : R) → W → M r)

def prefixType (r : R) (i : W) : Set (L.Formula (Iic i)) :=
  {φ | φ.Realize (fun j : Iic i => v r j.val)}

def singletonName (r : R) (i : W) : SingletonName L W :=
  ⟨i,prefixType M v r i⟩

def singletonFamily : Family L M₀ R (SingletonName L W) where
  model := M
  visible r := range (singletonName M v r)
  value r x := v r x.1

theorem name_of_visible {r : R} {x : SingletonName L W}
    (hx : x ∈ (singletonFamily M v).visible r) :
    singletonName M v r x.1 = x := by
  obtain ⟨i,rfl⟩ := hx
  rfl

theorem prefixType_restrict {r t : R} {i k : W} (hi : i ≤ k)
    (he : prefixType M v r k = prefixType M v t k) :
    prefixType M v r i = prefixType M v t i := by
  let f (j : Iic i) : Iic k := ⟨j.val,j.property.trans hi⟩
  ext φ
  have hh : φ.relabel f ∈ prefixType M v r k ↔ φ.relabel f ∈ prefixType M v t k := by rw [he]
  simpa only [prefixType,Set.mem_ofPred_eq,Formula.realize_relabel,Function.comp_def,f] using hh

theorem name_restrict {r t : R} {i k : W} (hi : i ≤ k)
    (he : prefixType M v r k = prefixType M v t k) :
    singletonName M v r i = singletonName M v t i :=
  congrArg (Sigma.mk i) (prefixType_restrict M v hi he)

/-- Actual singleton histories from complete prefix types satisfy the
finite shared-name transport condition. The maximum is over a finite
set of used names, not the possibly singular stage order. -/
theorem singleton_amalgamates : (singletonFamily M v).Amalgamates := by
  classical
  intro r rows s hs hseen
  let t := s.image Sigma.fst
  have ht : t.Nonempty := hs.image _
  let k := t.max' ht
  have hk : k ∈ t := Finset.max'_mem _ _
  obtain ⟨b,hb,hbk⟩ := Finset.mem_image.mp hk
  have hbr : singletonName M v r b.1 = b := name_of_visible M v (hseen b hb).1
  obtain ⟨j,hjr,hbj⟩ := (hseen b hb).2
  have hbj' : singletonName M v j b.1 = b := name_of_visible M v hbj
  have htypeb : prefixType M v r b.1 = prefixType M v j b.1 :=
    eq_of_heq (Sigma.mk.inj_iff.mp (hbr.trans hbj'.symm)).2
  have htype : prefixType M v r k = prefixType M v j k := (hbk : b.1 = k) ▸ htypeb
  have hle (x : s) : x.val.1 ≤ k := Finset.le_max' t _ (Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩)
  refine ⟨j,hjr,?_,?_⟩
  · intro x hx
    have hr := name_of_visible M v (hseen x hx).1
    exact ⟨x.1,(name_restrict M v (hle ⟨x,hx⟩) htype).symm.trans hr⟩
  · intro c hc
    have hcle (x : c.vars) : x.val.1 ≤ k := hle ⟨x.val,by
      let b := x.val
      have hB : b ∈ c.vars := x.property
      exact hc ▸ hB⟩
    let f (x : c.vars) : Iic k := ⟨x.val.1,hcle x⟩
    have hh : c.formula.relabel f ∈ prefixType M v r k ↔
        c.formula.relabel f ∈ prefixType M v j k := by rw [htype]
    change c.formula.Realize (fun x : c.vars => v r x.val.1) ↔
      c.formula.Realize (fun x : c.vars => v j x.val.1)
    simpa only [prefixType,Set.mem_ofPred_eq,Formula.realize_relabel,Function.comp_def,f] using hh

end InvariantsUniversality.ModelHistory


namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
universe u r
variable {L : Language.{u,u}} {W M₀ : Type u} {R : Type r}
variable [L.Structure M₀] [LinearOrder W]
variable (M : R → (L.completeTheory M₀).ModelType.{u,u,u})
variable (v : (r : R) → W → M r)

theorem Singleton_preserves_formula (N : (singletonFamily M v).historyTheory.ModelType.{u,u,u})
    (r : R) {n : ℕ} (φ : L.Formula (Fin n)) (a : Fin n → W) :
    letI : L.Structure N := (L.lhomWithConstants (SingletonName L W)).reduct N
    φ.Realize (fun i => (L.con (singletonName M v r (a i)) : N)) ↔
      φ.Realize (fun i => v r (a i)) := by
  classical
  letI : L.Structure N := (L.lhomWithConstants (SingletonName L W)).reduct N
  let F := singletonFamily M v
  let t (i : Fin n) := singletonName M v r (a i)
  let S := Finset.univ.image t
  let f (i : Fin n) : S := ⟨t i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have go (ψ : L.Formula (Fin n)) (hψ : ψ.Realize (fun i => v r (a i))) :
      ψ.Realize (fun i => (L.con (t i) : N)) := by
    let c : Clause L (SingletonName L W) := ⟨S,ψ.relabel f⟩
    have hv : (↑S : Set (SingletonName L W)) ⊆ F.visible r := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨a i,rfl⟩
    have hc : c.Holds (F.value r) := Formula.realize_relabel.mpr hψ
    exact Formula.realize_relabel.mp (F.history_realizes_of_model N ⟨r,c,hv,hc⟩)
  constructor
  · intro hh
    by_contra h
    have hNot := (Formula.realize_not (φ := φ) (v := fun i => v r (a i))).mpr h
    exact (Formula.realize_not.mp (go φ.not hNot)) hh
  · exact go φ

noncomputable def singletonElementary (N : (singletonFamily M v).historyTheory.ModelType.{u,u,u})
    (r : R) (hr : Surjective (v r)) :
    letI : L.Structure N := (L.lhomWithConstants (SingletonName L W)).reduct N
    M r ↪ₑ[L] N := by
  letI : L.Structure N := (L.lhomWithConstants (SingletonName L W)).reduct N
  let pick (x : M r) := Classical.choose (hr x)
  have hPick (x : M r) : v r (pick x) = x := Classical.choose_spec (hr x)
  refine ⟨fun x => (L.con (singletonName M v r (pick x)) : N),?_⟩
  intro n φ xs
  have h := Singleton_preserves_formula M v N r φ (pick ∘ xs)
  simpa only [Function.comp_def,hPick] using h

end InvariantsUniversality.ModelHistory



namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal Ordinal
open scoped FirstOrder Cardinal Ordinal

universe u
variable {L : Language.{u,u}}

theorem card_Iic_ord_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (i : κ.ord.ToType) :
    #(Iic i) < κ := by
  classical
  have hio : #(Iio i) < κ := by
    letI : IsWellOrder κ.ord.ToType (· < ·) := isWellOrder_lt
    calc
      #(Iio i) = (Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) i).card :=
        (Ordinal.card_typein (r := (· < ·)) i).symm
      _ < κ := Cardinal.lt_ord.mp (by simpa only [Ordinal.type_toType] using
        (Ordinal.typein_lt_type (· < ·) i))
  let f (j : Iic i) : Option (Iio i) := if h : j.val < i then some ⟨j.val,h⟩ else none
  have hf : Injective f := by
    intro x y h
    by_cases hx : x.val < i <;> by_cases hy : y.val < i
    · have he : some (⟨x.val,hx⟩ : Iio i) = some ⟨y.val,hy⟩ := by
        simpa only [f,dite_eq_left hx,dite_eq_left hy] using h
      exact Subtype.ext (congrArg (fun t : Iio i => t.val) (Option.some.inj he))
    · simp [f,hx,hy] at h
    · simp [f,hx,hy] at h
    · exact Subtype.ext ((le_antisymm x.property (le_of_not_gt hx)).trans
        (le_antisymm y.property (le_of_not_gt hy)).symm)
  exact (Cardinal.mk_le_of_injective hf).trans_lt
    (by rw [Cardinal.mk_option]; exact Cardinal.add_lt_of_lt hκ.le hio (one_lt_aleph0.trans hκ))

theorem card_formulas_le (A : Type u) : #(L.Formula A) ≤ max ℵ₀ (#A + L.card) := by
  let f (φ : L.Formula A) : Σ n, L.BoundedFormula A n := ⟨0,φ⟩
  have hf : Injective f := fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (Cardinal.mk_le_of_injective hf).trans
    (by simpa only [Cardinal.lift_id] using
      (FirstOrder.Language.BoundedFormula.card_le (L := L) (α := A)))

theorem singletonName_card {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hL : L.card < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) :
    #(SingletonName L κ.ord.ToType) ≤ κ := by
  have hty (i : κ.ord.ToType) : #(Set (L.Formula (Iic i))) ≤ κ := by
    rw [Cardinal.mk_set]
    exact (Cardinal.le_powerlt 2 ((card_formulas_le _).trans_lt (max_lt_iff.mpr
      ⟨hκ,Cardinal.add_lt_of_lt hκ.le (card_Iic_ord_lt hκ i) hL⟩))).trans_eq hpow
  rw [SingletonName,Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ => κ) hty).trans ?_
  rw [Cardinal.sum_const',Cardinal.mk_toType,Cardinal.card_ord]
  exact (Cardinal.mul_eq_left hκ.le le_rfl (ne_of_gt (aleph0_pos.trans hκ))).le

/-- Singleton history universality, at the exact cardinal-arithmetic
hypothesis of the book. No regularity or cofinality assumption on κ. -/
theorem exists_elementarilyUniversal_model (M₀ : Type u) [L.Structure M₀] [Nonempty M₀]
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hL : L.card < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) :
    ∃ N : (L.completeTheory M₀).ModelType.{u,u,u}, #N ≤ κ ∧
      ∀ M : (L.completeTheory M₀).ModelType.{u,u,u}, #M ≤ κ →
        Nonempty (M ↪ₑ[L] N) := by
  classical
  let R := {M : (L.completeTheory M₀).ModelType.{u,u,u} // #M ≤ κ}
  let W := κ.ord.ToType
  let M (r : R) := r.val
  have hEmb (r : R) : Nonempty ((M r).Carrier ↪ W) := by
    apply (Cardinal.le_def _ _).mp
    rw [Cardinal.mk_toType,Cardinal.card_ord]
    exact r.property
  let f (r : R) := Classical.choice (hEmb r)
  let v (r : R) : W → M r := Function.invFun (f r)
  have hv (r : R) : Surjective (v r) :=
    (Function.leftInverse_invFun (f r).injective).surjective
  let F := singletonFamily M v
  obtain ⟨N,hN⟩ := F.smallHistoryModel (singleton_amalgamates M v) κ hκ.le hL.le
    (singletonName_card hκ hL hpow)
  let D := SingletonName L W
  let N₀ : (L.completeTheory M₀).ModelType :=
    (N.subtheoryModel (show F.baseTheory ⊆ F.historyTheory from subset_union_left)).reduct
      (L.lhomWithConstants D)
  refine ⟨N₀,hN,?_⟩
  intro A hA
  exact ⟨singletonElementary M v N ⟨A,hA⟩ (hv ⟨A,hA⟩)⟩

end InvariantsUniversality.ModelHistory



namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function
open scoped FirstOrder

universe u r

namespace Clause
variable {L : Language.{u,u}} {D E : Type u}

/-- Reindex the finite support by an arbitrary slot map, preserving
repetitions and equalities among variable assignments. -/
noncomputable def reindex (c : Clause L D) (f : c.vars → E) : Clause L E := by
  classical
  let S := Finset.univ.image f
  exact ⟨S, c.formula.relabel (fun x => ⟨f x, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩)⟩

theorem mem_reindex_vars (c : Clause L D) (f : c.vars → E) (y : E) :
    y ∈ (c.reindex f).vars ↔ ∃ x : c.vars, f x = y := by
  classical
  change y ∈ Finset.univ.image f ↔ _
  simp

theorem reindex_holds {M : Type u} [L.Structure M] (c : Clause L D) (f : c.vars → E) (a : E → M) :
    (c.reindex f).Holds a ↔ c.formula.Realize (a ∘ f) := by
  apply Formula.realize_relabel

end Clause

variable {L : Language.{u,u}} {M₀ W : Type u} {R : Type r} [L.Structure M₀] [LinearOrder W]
variable {P : W → Type u}

abbrev BlockSlot (P : W → Type u) := Σ i, P i

abbrev PrefixSlot (P : W → Type u) (i : W) := {s : BlockSlot P // s.1 ≤ i}

structure OrderedBlocks (L : Language.{u,u}) (M₀ : Type u) [L.Structure M₀] (R : Type r)
    (P : W → Type u) where
  model : R → (L.completeTheory M₀).ModelType.{u,u,u}
  present : R → Set (BlockSlot P)
  tuple : (r : R) → present r → model r

namespace OrderedBlocks

variable (B : OrderedBlocks L M₀ R P)

noncomputable def valAt (r : R) (s : BlockSlot P) : B.model r := by
  classical
  exact if h : s ∈ B.present r then B.tuple r ⟨s,h⟩ else Classical.choice inferInstance

theorem valAt_present (r : R) (s : B.present r) : B.valAt r s.val = B.tuple r s := by
  classical
  exact dite_eq_left s.property

def prefixShape (r : R) (i : W) : Set (PrefixSlot P i) :=
  (fun s => s.val) ⁻¹' B.present r

noncomputable def prefixTruth (r : R) (i : W) : Set (Clause L (PrefixSlot P i)) :=
  { c | (↑c.vars : Set (PrefixSlot P i)) ⊆ B.prefixShape r i ∧
    c.Holds (fun x => B.valAt r x.val) }

abbrev BirthName (L : Language.{u,u}) (P : W → Type u) :=
  Σ i, P i × Set (PrefixSlot P i) × Set (Clause L (PrefixSlot P i))

def birthSlot (d : BirthName L P) : BlockSlot P := ⟨d.1,d.2.1⟩

noncomputable def rawName (r : R) (s : BlockSlot P) : BirthName L P :=
  ⟨s.1,s.2,B.prefixShape r s.1,B.prefixTruth r s.1⟩

theorem rawName_slot (r : R) (s : BlockSlot P) : birthSlot (B.rawName r s) = s := by
  cases s
  rfl

def usedBirthNames : Set (BirthName L P) :=
  {d | ∃ r : R, ∃ s : B.present r, B.rawName r s.val = d}

abbrev Names := ↥B.usedBirthNames

noncomputable def name (r : R) (s : B.present r) : B.Names :=
  ⟨B.rawName r s.val,⟨r,s,rfl⟩⟩

noncomputable def family : Family L M₀ R B.Names where
  model := B.model
  visible r := range (B.name r)
  value r d := B.valAt r (birthSlot d.val)

theorem visible_present {r : R} {d : B.Names} (h : d ∈ B.family.visible r) :
    birthSlot d.val ∈ B.present r ∧ B.rawName r (birthSlot d.val) = d.val := by
  obtain ⟨s,rfl⟩ := h
  simpa only [name,rawName_slot] using
    (show s.val ∈ B.present r ∧ B.rawName r s.val = B.rawName r s.val from ⟨s.property,rfl⟩)

theorem prefix_eq_of_rawName {r t : R} {s : BlockSlot P} (h : B.rawName r s = B.rawName t s) :
    B.prefixShape r s.1 = B.prefixShape t s.1 ∧ B.prefixTruth r s.1 = B.prefixTruth t s.1 := by
  have hg := eq_of_heq ((Sigma.mk.inj_iff.mp h).2)
  exact ⟨congrArg (fun p => p.2.1) hg,congrArg (fun p => p.2.2) hg⟩

def includePrefix {i k : W} (h : i ≤ k) (x : PrefixSlot P i) : PrefixSlot P k :=
  ⟨x.val,x.property.trans h⟩

theorem prefix_eq_restrict {r t : R} {i k : W} (hi : i ≤ k)
    (hS : B.prefixShape r k = B.prefixShape t k) (hT : B.prefixTruth r k = B.prefixTruth t k) :
    B.prefixShape r i = B.prefixShape t i ∧ B.prefixTruth r i = B.prefixTruth t i := by
  refine ⟨?_ ,?_⟩
  · ext x
    change includePrefix hi x ∈ B.prefixShape r k ↔ includePrefix hi x ∈ B.prefixShape t k
    rw [hS]
  · ext c
    let f (x : c.vars) := includePrefix hi x.val
    have htest (r : R) : c ∈ B.prefixTruth r i ↔ c.reindex f ∈ B.prefixTruth r k := by
      change (_ ∧ _) ↔ (_ ∧ _)
      apply and_congr
      · constructor
        · intro h x hx
          obtain ⟨y,rfl⟩ := (c.mem_reindex_vars f x).mp hx
          exact h y.property
        · intro h x hx
          exact h ((c.mem_reindex_vars f (f ⟨x,hx⟩)).mpr ⟨⟨x,hx⟩,rfl⟩)
      · exact (c.reindex_holds f (fun x => B.valAt r x.val)).symm
    rw [htest r,htest t,hT]

theorem name_eq_at_earlier {r t : R} {k : W} (x : BlockSlot P) (hx : x.1 ≤ k)
    (hS : B.prefixShape r k = B.prefixShape t k) (hT : B.prefixTruth r k = B.prefixTruth t k) :
    B.rawName r x = B.rawName t x := by
  obtain ⟨hs,ht⟩ := B.prefix_eq_restrict hx hS hT
  unfold rawName
  rw [hs,ht]

/-- The last-born common name supplies an entire common typed prefix, including
all earlier blocks and every position of the final shared block. -/
theorem block_amalgamates : B.family.Amalgamates := by
  classical
  intro r rows s hs hseen
  let stage (x : B.Names) := (birthSlot x.val).1
  let stages := s.image stage
  have hS : stages.Nonempty := hs.image _
  let k := stages.max' hS
  have hk : k ∈ stages := Finset.max'_mem _ _
  obtain ⟨b,hb,hbk⟩ := Finset.mem_image.mp hk
  obtain ⟨j,hjr,hbj⟩ := (hseen b hb).2
  have hr := B.visible_present (hseen b hb).1
  have ht := B.visible_present hbj
  have hBoth := B.prefix_eq_of_rawName (hr.2.trans ht.2.symm)
  have hBe : (birthSlot b.val).1 = k := hbk
  have hShape : B.prefixShape r k = B.prefixShape j k := hBe ▸ hBoth.1
  have hTruth : B.prefixTruth r k = B.prefixTruth j k := hBe ▸ hBoth.2
  have hle (x : B.Names) (hx : x ∈ s) : (birthSlot x.val).1 ≤ k :=
    Finset.le_max' stages _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  have inTarget (x : B.Names) (hx : x ∈ s) : birthSlot x.val ∈ B.present j := by
    let y : PrefixSlot P k := ⟨birthSlot x.val,hle x hx⟩
    have H : y ∈ B.prefixShape r k := (B.visible_present (hseen x hx).1).1
    rw [hShape] at H
    exact H
  refine ⟨j,hjr,?_ ,?_⟩
  · intro x hx
    refine ⟨⟨birthSlot x.val,inTarget x hx⟩,Subtype.ext ?_⟩
    exact (B.name_eq_at_earlier (birthSlot x.val) (hle x hx) hShape hTruth).symm.trans
      (B.visible_present (hseen x hx).1).2
  · intro c hc
    let hs' (x : c.vars) : x.val ∈ s := hc ▸ x.property
    let f (x : c.vars) : PrefixSlot P k := ⟨birthSlot x.val.val,hle _ (hs' x)⟩
    have htest (i : R) (hpart : ∀ x ∈ s, birthSlot x.val ∈ B.present i) :
        c.Holds (B.family.value i) ↔ c.reindex f ∈ B.prefixTruth i k := by
      change _ ↔ (_ ∧ _)
      have hVars : (↑(c.reindex f).vars : Set (PrefixSlot P k)) ⊆ B.prefixShape i k := by
        intro y hy
        obtain ⟨x,rfl⟩ := (c.mem_reindex_vars f y).mp hy
        exact hpart _ (hs' x)
      exact (c.reindex_holds f (fun x => B.valAt i x.val)).symm.trans
        (and_iff_right hVars).symm
    rw [htest r (fun x hx => (B.visible_present (hseen x hx).1).1),
      htest j inTarget,hTruth]

end OrderedBlocks
end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.OrderedBlocks.block_amalgamates

namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal

universe u r v

section Formula
variable {L : Language.{u,u}} {D M₀ : Type u} {R : Type r} [L.Structure M₀]
variable (F : Family L M₀ R D)

theorem Family.visibleFormula (N : F.historyTheory.ModelType.{u,u,u}) (r : R)
    {X : Type v} (φ : L.Formula X) (a : X → F.visible r) :
    letI : L.Structure N := (L.lhomWithConstants D).reduct N
    φ.Realize (fun x => (L.con (a x).val : N)) ↔ φ.Realize (fun x => F.value r (a x).val) := by
  classical
  letI : L.Structure N := (L.lhomWithConstants D).reduct N
  let X₀ := ↥φ.freeVarFinset
  let ψ : L.Formula X₀ := φ.restrictFreeVar id
  let n (x : X₀) := (a x.val).val
  let S := Finset.univ.image n
  let f (x : X₀) : S := ⟨n x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  have hGo (p : L.Formula X₀) (hp : p.Realize (fun x => F.value r (n x))) :
      p.Realize (fun x => (L.con (n x) : N)) := by
    let c : Clause L D := ⟨S,p.relabel f⟩
    have hx : (↑S : Set D) ⊆ F.visible r := by
      intro y hy
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact (a x.val).property
    have hc : c.Holds (F.value r) := Formula.realize_relabel.mpr hp
    exact Formula.realize_relabel.mp (F.history_realizes_of_model N ⟨r,c,hx,hc⟩)
  have hFin : ψ.Realize (fun x => (L.con (n x) : N)) ↔ ψ.Realize (fun x => F.value r (n x)) := by
    constructor
    · intro h
      by_contra hn
      exact (Formula.realize_not.mp (hGo ψ.not (Formula.realize_not.mpr hn))) h
    · exact hGo ψ
  have hL : ψ.Realize (fun x => (L.con (n x) : N)) ↔ φ.Realize (fun x => (L.con (a x).val : N)) :=
    BoundedFormula.realize_restrictFreeVar _ (by intro x; rfl)
  have hR : ψ.Realize (fun x => F.value r (n x)) ↔ φ.Realize (fun x => F.value r (a x).val) :=
    BoundedFormula.realize_restrictFreeVar _ (by intro x; rfl)
  exact hL.symm.trans (hFin.trans hR)

end Formula

namespace OrderedBlocks

variable {L : Language.{u,u}} {M₀ W : Type u} {R : Type r} [L.Structure M₀] [LinearOrder W]
variable {P : W → Type u} (B : OrderedBlocks L M₀ R P)

theorem family_value_name (r : R) (s : B.present r) :
    B.family.value r (B.name r s) = B.tuple r s := by
  change B.valAt r (birthSlot (B.rawName r s.val)) = _
  rw [rawName_slot,valAt_present]

theorem realized_tuple_type (N : B.family.historyTheory.ModelType.{u,u,u}) (r : R)
    {X : Type v} (φ : L.Formula X) (a : X → B.present r) :
    letI : L.Structure N := (L.lhomWithConstants B.Names).reduct N
    φ.Realize (fun x => (L.con (B.name r (a x)) : N)) ↔ φ.Realize (fun x => B.tuple r (a x)) := by
  letI : L.Structure N := (L.lhomWithConstants B.Names).reduct N
  let f (x : X) : B.family.visible r := ⟨B.name r (a x),⟨a x,rfl⟩⟩
  have h := B.family.visibleFormula N r φ f
  change φ.Realize (fun x => (L.con (B.name r (a x)) : N)) ↔
    φ.Realize (fun x => B.family.value r (B.name r (a x))) at h
  have he : (fun x => B.family.value r (B.name r (a x))) = (fun x => B.tuple r (a x)) :=
    funext fun x => B.family_value_name r (a x)
  rw [he] at h
  exact h

/-- Full ordered-block history theorem with the printed cardinal bound, in an
actual model of the common complete theory. No bound on the number of rows,
no uniform block cardinality, and no regularity of the stage order are used. -/
theorem exists_block_history_evaluation [Nonempty M₀] :
    ∃ (N : (L.completeTheory M₀).ModelType.{u,u,u}) (e : B.Names → N),
      #N ≤ #B.Names + L.card + ℵ₀ ∧
        ∀ (r : R) (X : Type v) (φ : L.Formula X) (a : X → B.present r),
          φ.Realize (fun x => e (B.name r (a x))) ↔ φ.Realize (fun x => B.tuple r (a x)) := by
  classical
  let κ := #B.Names + L.card + ℵ₀
  have hD : #B.Names ≤ κ := (self_le_add_right _ _).trans (self_le_add_right _ _)
  have hL : L.card ≤ κ := (self_le_add_left _ _).trans (self_le_add_right _ _)
  have hκ : ℵ₀ ≤ κ := self_le_add_left _ _
  obtain ⟨N,hN⟩ := B.family.smallHistoryModel B.block_amalgamates κ hκ hL hD
  let N₀ : (L.completeTheory M₀).ModelType :=
    (N.subtheoryModel (show B.family.baseTheory ⊆ B.family.historyTheory from subset_union_left)).reduct
      (L.lhomWithConstants B.Names)
  refine ⟨N₀,fun d => (L.con d : N),hN,?_⟩
  intro r X φ a
  exact B.realized_tuple_type N r φ a

end OrderedBlocks
end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.Family.visibleFormula
#print axioms InvariantsUniversality.ModelHistory.OrderedBlocks.exists_block_history_evaluation

namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal

universe u r
variable {L : Language.{u,u}} {M₀ W : Type u} {R : Type r} [L.Structure M₀] [LinearOrder W]
variable {P : W → Type u}

theorem card_finset_le_of_card {X : Type u} {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hX : #X ≤ μ) :
    #(Finset X) ≤ μ := by
  let f : X ↪ μ.out := Classical.choice ((Cardinal.le_def _ _).mp ((Cardinal.mk_out μ).symm ▸ hX))
  letI : Infinite μ.out := Cardinal.aleph0_le_mk_iff.mp ((Cardinal.mk_out μ).symm ▸ hμ)
  exact (Cardinal.mk_le_of_injective (Finset.map_injective f)).trans_eq
    ((Cardinal.mk_finset_of_infinite _).trans (Cardinal.mk_out μ))

theorem Clause.card_le_of_card {X : Type u} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hL : L.card ≤ μ) (hX : #X ≤ μ) : #(Clause L X) ≤ μ := by
  let f (c : Clause L X) : Σ s : Finset X, L.Formula s := ⟨c.vars,c.formula⟩
  have hf : Injective f := by
    intro a b ab
    cases a
    cases b
    cases ab
    rfl
  have hF (S : Finset X) : #(L.Formula S) ≤ μ := by
    have hs : #↥S ≤ μ := (Cardinal.mk_subtype_le _).trans hX
    exact (card_formulas_le S).trans (max_le hμ ((add_le_add hs hL).trans_eq
      (Cardinal.add_eq_left hμ le_rfl)))
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ (fun _ => μ) hF).trans (by
    rw [Cardinal.sum_const']
    exact (mul_le_mul' (card_finset_le_of_card hμ hX) (show μ ≤ μ from le_rfl)).trans_eq
      (Cardinal.mul_eq_left hμ le_rfl (ne_of_gt (aleph0_pos.trans_le hμ))))

theorem prefixSlot_card_le (i : W) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (hW : #(Iic i) ≤ μ) (hP : ∀ j ≤ i, #(P j) ≤ μ) : #(PrefixSlot P i) ≤ μ := by
  let e : PrefixSlot P i ≃ (Σ j : Iic i, P j.val) := {
    toFun x := ⟨⟨x.val.1,x.property⟩,x.val.2⟩
    invFun x := ⟨⟨x.1.val,x.2⟩,x.1.property⟩
    left_inv x := by cases x; rfl
    right_inv x := by cases x; rfl
  }
  rw [Cardinal.mk_congr e,Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum (fun (x : Iic i) => #(P x.val)) (fun _ => μ) (fun x => hP x.val x.property)).trans (by
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hW (show μ ≤ μ from le_rfl)).trans_eq
      (Cardinal.mul_eq_left hμ le_rfl (ne_of_gt (aleph0_pos.trans_le hμ))))

namespace OrderedBlocks

abbrev BirthFiber (L : Language.{u,u}) (P : W → Type u) (i : W) :=
  P i × Set (PrefixSlot P i) × Set (Clause L (PrefixSlot P i))

theorem birthFiber_card (i : W) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (hL : L.card ≤ μ) (hPrefix : #(PrefixSlot P i) ≤ μ) :
    #(BirthFiber L P i) ≤ 2 ^ μ := by
  have hs : #(Set (PrefixSlot P i)) ≤ 2 ^ μ := by
    rw [Cardinal.mk_set]
    exact Cardinal.power_le_power_left two_ne_zero hPrefix
  have ht : #(Set (Clause L (PrefixSlot P i))) ≤ 2 ^ μ := by
    rw [Cardinal.mk_set]
    exact Cardinal.power_le_power_left two_ne_zero (Clause.card_le_of_card hμ hL hPrefix)
  have hp : #(P i) ≤ μ := (Cardinal.mk_le_of_injective (f := fun x => (⟨⟨i,x⟩,le_rfl⟩ : PrefixSlot P i))
    (by intro a b h; cases h; rfl)).trans hPrefix
  have hc : ℵ₀ ≤ 2 ^ μ := hμ.trans (Cardinal.cantor μ).le
  have hn : (2 : Cardinal) ^ μ ≠ 0 := ne_of_gt (aleph0_pos.trans_le hc)
  change #(P i × Set (PrefixSlot P i) × Set (Clause L (PrefixSlot P i))) ≤ 2 ^ μ
  rw [Cardinal.mk_prod,Cardinal.mk_prod]
  simp only [Cardinal.lift_id]
  exact (mul_le_mul' (hp.trans (Cardinal.cantor μ).le) ((mul_le_mul' hs ht).trans_eq
    (Cardinal.mul_eq_left hc le_rfl hn))).trans_eq (Cardinal.mul_eq_left hc le_rfl hn)

variable (B : OrderedBlocks L M₀ R P)

abbrev NamesBornAt (i : W) := {d : B.Names // d.val.1 = i}

theorem namesBornAt_card (i : W) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (hL : L.card ≤ μ) (hPrefix : #(PrefixSlot P i) ≤ μ) :
    #(B.NamesBornAt i) ≤ 2 ^ μ := by
  let f (x : B.NamesBornAt i) : BirthFiber L P i := x.property ▸ x.val.val.2
  have hf : Injective f := by
    rintro ⟨⟨⟨j,a⟩,ha⟩,hj⟩ ⟨⟨⟨k,b⟩,hb⟩,hk⟩ hab
    change j = i at hj
    change k = i at hk
    subst j; subst k
    exact Subtype.ext (Subtype.ext (congrArg (Sigma.mk i) hab))
  exact (Cardinal.mk_le_of_injective hf).trans (birthFiber_card i hμ hL hPrefix)

theorem names_card_of_local_bounds {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hW : #W ≤ κ)
    (hLocal : ∀ i, ∃ μ : Cardinal.{u}, ℵ₀ ≤ μ ∧ L.card ≤ μ ∧ #(PrefixSlot P i) ≤ μ ∧ 2 ^ μ ≤ κ) :
    #B.Names ≤ κ := by
  have hf (i : W) : #(BirthFiber L P i) ≤ κ := by
    obtain ⟨μ,hμ,hL,hP,hpow⟩ := hLocal i
    exact (birthFiber_card i hμ hL hP).trans hpow
  refine (Cardinal.mk_subtype_le _).trans ?_
  change #(Σ i, BirthFiber L P i) ≤ κ
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ (fun _ => κ) hf).trans (by
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hW (show κ ≤ κ from le_rfl)).trans_eq
      (Cardinal.mul_eq_left hκ le_rfl (ne_of_gt (aleph0_pos.trans_le hκ))))

end OrderedBlocks
end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.OrderedBlocks.namesBornAt_card
#print axioms InvariantsUniversality.ModelHistory.OrderedBlocks.names_card_of_local_bounds

namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
universe u r v

namespace OrderedBlocks

variable {L : Language.{u,u}} {M₀ W : Type u} {R : Type r} [L.Structure M₀] [LinearOrder W]
variable {P : W → Type u} (B : OrderedBlocks L M₀ R P)

/-- Stage-local cardinal estimates can be applied simultaneously, including
at a singular limit. The evaluation preserves actual FOL truth. -/
theorem exists_block_history_small [Nonempty M₀] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hL : L.card ≤ κ) (hW : #W ≤ κ)
    (hLocal : ∀ i, ∃ μ : Cardinal.{u}, ℵ₀ ≤ μ ∧ L.card ≤ μ ∧ #(PrefixSlot P i) ≤ μ ∧ 2 ^ μ ≤ κ) :
    ∃ (N : (L.completeTheory M₀).ModelType.{u,u,u}) (e : B.Names → N),
      #N ≤ κ ∧
        ∀ (r : R) (X : Type v) (φ : L.Formula X) (a : X → B.present r),
          φ.Realize (fun x => e (B.name r (a x))) ↔ φ.Realize (fun x => B.tuple r (a x)) := by
  obtain ⟨N,e,hN,hType⟩ := B.exists_block_history_evaluation
  have hNames := B.names_card_of_local_bounds hκ hW hLocal
  have hN' : #N ≤ κ := hN.trans
    ((add_le_add ((add_le_add hNames hL).trans_eq (Cardinal.add_eq_left hκ le_rfl)) hκ).trans_eq
      (Cardinal.add_eq_left hκ le_rfl))
  exact ⟨N,e,hN',hType⟩

end OrderedBlocks
end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.OrderedBlocks.exists_block_history_small

namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function
open scoped FirstOrder
universe u r
variable {L : Language.{u,u}}

def FiniteWalk {A : Type u} (Adj : A → A → Prop) : ℕ → A → A → Prop
  | 0,x,y => x = y
  | n+1,x,y => ∃ z, Adj x z ∧ FiniteWalk Adj n z y

theorem FiniteWalk.map {A C : Type u} {U : A → A → Prop} {V : C → C → Prop}
    (f : A → C) (h : ∀ x y, U x y → V (f x) (f y)) {n : ℕ} {x y : A}
    (p : FiniteWalk U n x y) : FiniteWalk V n (f x) (f y) := by
  induction n generalizing x y with
  | zero => exact congrArg f p
  | succ n ih =>
    obtain ⟨z,hz,hw⟩ := p
    exact ⟨f z,h x z hz,ih hw⟩

theorem FiniteWalk.lift {A C : Type u} {V : C → C → Prop} (f : A → C)
    (hf : Injective f) (h : ∀ x y, V (f x) y → ∃ z, f z = y) {n : ℕ} {x y : A}
    (p : FiniteWalk V n (f x) (f y)) : FiniteWalk (fun x y => V (f x) (f y)) n x y := by
  induction n generalizing x y with
  | zero => exact hf p
  | succ n ih =>
    obtain ⟨z,hz,hw⟩ := p
    obtain ⟨a,rfl⟩ := h x z hz
    exact ⟨a,hz,ih hw⟩

def readBinary {A : Type u} [L.Structure A] (ρ : L.Formula (Fin 2)) (x y : A) : Prop :=
  ρ.Realize ![x,y]

def walkToNew : Fin 2 → Fin 2 ⊕ Unit := ![.inl 0,.inr ()]
def walkFromNew : Fin 2 → Fin 2 ⊕ Unit := ![.inr (),.inl 1]

/-- A length-n finite walk is a first-order formula with just its endpoints
free; all internal points are genuinely quantified in the ambient model. -/
noncomputable def walkFormula (ρ : L.Formula (Fin 2)) : ℕ → L.Formula (Fin 2)
  | 0 => (Term.var 0 : L.Term (Fin 2)).equal (Term.var 1)
  | n+1 => ((ρ.relabel walkToNew) ⊓ ((walkFormula ρ n).relabel walkFromNew)).iExs Unit

theorem realize_walkFormula {A : Type u} [L.Structure A] (ρ : L.Formula (Fin 2)) (n : ℕ) (x y : A) :
    (walkFormula ρ n).Realize ![x,y] ↔ FiniteWalk (readBinary ρ) n x y := by
  induction n generalizing x y with
  | zero => simp [walkFormula,FiniteWalk,Formula.realize_equal,Term.realize_var]
  | succ n ih =>
    simp only [walkFormula,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel]
    have hL (a : Unit → A) : Sum.elim (![x,y] : Fin 2 → A) a ∘ walkToNew = ![x,a ()] := by
      funext i
      fin_cases i <;> rfl
    have hR (a : Unit → A) : Sum.elim (![x,y] : Fin 2 → A) a ∘ walkFromNew = ![a (),y] := by
      funext i
      fin_cases i <;> rfl
    simp only [hL,hR,ih]
    exact ⟨fun ⟨a,ha,hw⟩ => ⟨a (),ha,hw⟩,fun ⟨a,ha,hw⟩ => ⟨fun _ => a,ha,hw⟩⟩

namespace OrderedBlocks
variable {M₀ W : Type u} {R : Type r} [L.Structure M₀] [LinearOrder W]
variable {P : W → Type u} (B : OrderedBlocks L M₀ R P)

def edgeOnNames (ρ : L.Formula (Fin 2)) (x y : B.Names) : Prop :=
  ∃ r : R, ∃ a b : B.present r, B.name r a = x ∧ B.name r b = y ∧
    readBinary ρ (B.tuple r a) (B.tuple r b)

variable {N : (L.completeTheory M₀).ModelType.{u,u,u}} (e : B.Names → N)
variable (hEval : ∀ (r : R) (φ : L.Formula (Fin 2)) (a : Fin 2 → B.present r),
  φ.Realize (fun x => e (B.name r (a x))) ↔ φ.Realize (fun x => B.tuple r (a x)))

include hEval

theorem pair_realize (r : R) (φ : L.Formula (Fin 2)) (a b : B.present r) :
    φ.Realize ![e (B.name r a),e (B.name r b)] ↔ φ.Realize ![B.tuple r a,B.tuple r b] := by
  have h := hEval r φ ![a,b]
  have he1 : (fun x => e (B.name r ((![a,b] : Fin 2 → B.present r) x))) =
      ![e (B.name r a),e (B.name r b)] := by funext i; fin_cases i <;> rfl
  have he2 : (fun x => B.tuple r ((![a,b] : Fin 2 → B.present r) x)) =
      ![B.tuple r a,B.tuple r b] := by funext i; fin_cases i <;> rfl
  rwa [he1,he2] at h

theorem edgeOnNames_realize (ρ : L.Formula (Fin 2)) (x y : B.Names) :
    B.edgeOnNames ρ x y → readBinary ρ (e x) (e y) := by
  rintro ⟨r,a,b,rfl,rfl,h⟩
  exact (B.pair_realize e hEval r ρ a b).mpr h

theorem tuple_name_injective (r : R) (hf : Injective (B.tuple r)) : Injective (B.name r) := by
  intro a b hab
  let φ := (Term.var 0 : L.Term (Fin 2)).equal (Term.var 1)
  have he : φ.Realize ![e (B.name r a),e (B.name r b)] := by simp [φ,hab,Term.realize_var]
  have ht := (B.pair_realize e hEval r φ a b).mp he
  exact hf (by simpa [φ,Formula.realize_equal,Term.realize_var] using ht)

/-- The graph on history names has exactly the same finite-walk lengths on
the original row, provided the original row is closed under neighbors in
its model. This guard holds automatically for the disjoint-union row
in the graph proof; no test of an open or approximate graph is substituted. -/
theorem name_finiteWalk_iff (ρ : L.Formula (Fin 2)) (r : R)
    (hf : Injective (B.tuple r))
    (hClosed : ∀ (a : B.present r) (y : B.model r), readBinary ρ (B.tuple r a) y →
      ∃ b, B.tuple r b = y)
    (n : ℕ) (a b : B.present r) :
    FiniteWalk (B.edgeOnNames ρ) n (B.name r a) (B.name r b) ↔
      FiniteWalk (fun x y => readBinary ρ (B.tuple r x) (B.tuple r y)) n a b := by
  constructor
  · intro h
    have hN := FiniteWalk.map e (fun x y => B.edgeOnNames_realize e hEval ρ x y) h
    have he := (realize_walkFormula _ _ _ _).mpr hN
    have hOld := (realize_walkFormula _ _ _ _).mp
      ((B.pair_realize e hEval r (walkFormula ρ n) a b).mp he)
    exact FiniteWalk.lift (B.tuple r) hf hClosed hOld
  · exact FiniteWalk.map (B.name r) (fun x y h => ⟨r,x,y,rfl,rfl,h⟩)

end OrderedBlocks
end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.realize_walkFormula
#print axioms InvariantsUniversality.ModelHistory.OrderedBlocks.name_finiteWalk_iff

namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
universe u

theorem finiteWalk_stock {A : Type u} {G : SimpleGraph A} {n : ℕ} {x y : A} :
    FiniteWalk G.Adj n x y ↔ ∃ p : G.Walk x y, p.length = n := by
  constructor
  · induction n generalizing x y with
    | zero =>
      intro p
      change x = y at p
      subst y
      exact ⟨SimpleGraph.Walk.nil,rfl⟩
    | succ n ih =>
      rintro ⟨z,h,hw⟩
      obtain ⟨p,hp⟩ := ih hw
      exact ⟨p.cons h,by simp [hp]⟩
  · rintro ⟨p,rfl⟩
    induction p with
    | nil => rfl
    | cons h p ih => exact ⟨_,h,ih⟩

theorem edist_eq_of_walk_lengths {A C : Type u} (G : SimpleGraph A) (H : SimpleGraph C)
    (f : A → C) (h : ∀ n x y, FiniteWalk H.Adj n (f x) (f y) ↔ FiniteWalk G.Adj n x y) :
    ∀ x y, H.edist (f x) (f y) = G.edist x y := by
  intro x y
  rw [SimpleGraph.edist_eq_sInf,SimpleGraph.edist_eq_sInf]
  congr 1
  ext d
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨q,hq⟩ := finiteWalk_stock.mp ((h p.length x y).mp (finiteWalk_stock.mpr ⟨p,rfl⟩))
    exact ⟨q,congrArg (fun n : ℕ => (n : ℕ∞)) hq⟩
  · rintro ⟨p,rfl⟩
    obtain ⟨q,hq⟩ := finiteWalk_stock.mp ((h p.length x y).mpr (finiteWalk_stock.mpr ⟨p,rfl⟩))
    exact ⟨q,congrArg (fun n : ℕ => (n : ℕ∞)) hq⟩

inductive HistoryGraphPred (C : Type u) : ℕ → Type u where
  | edge : HistoryGraphPred C 2
  | label : C → HistoryGraphPred C 1

abbrev HistoryGraphLanguage (C : Type u) : Language.{u,u} :=
  ⟨fun _ => PEmpty,HistoryGraphPred C⟩


theorem historyGraphLanguage_card_le {C : Type u} {μ : Cardinal.{u}}
    (hμ : ℵ₀ ≤ μ) (hC : #C ≤ μ) : (HistoryGraphLanguage C).card ≤ μ := by
  let f : (Σ n, HistoryGraphPred C n) → Option C := fun ⟨_,a⟩ => match a with
    | .edge => none
    | .label c => some c
  have hf : Injective f := by
    rintro ⟨_,a⟩ ⟨_,b⟩ h
    cases a <;> cases b
    · rfl
    · contradiction
    · contradiction
    · have he := Option.some.inj h
      subst he
      rfl
  rw [Language.card_eq_card_functions_add_card_relations]
  simp only [Cardinal.lift_id,← Cardinal.mk_sigma]
  change #(Σ _ : ℕ, PEmpty.{u+1}) + #(Σ n, HistoryGraphPred C n) ≤ μ
  haveI : IsEmpty (Σ _ : ℕ, PEmpty.{u+1}) := ⟨fun x => x.2.elim⟩
  simp only [Cardinal.mk_eq_zero,zero_add]
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [Cardinal.mk_option]
  exact (add_le_add hC (one_lt_aleph0.le.trans hμ)).trans_eq (Cardinal.add_eq_left hμ le_rfl)

section DisjointGraph

variable {W R C : Type u} [LinearOrder W] {P : W → Type u}
variable {V : R → Type u} (G : ∀ r, SimpleGraph (V r)) (lab : ∀ r, V r → C)

def disjointAdj (x y : Σ r, V r) : Prop :=
  ∃ h : x.1 = y.1, (G x.1).Adj x.2 (h.symm ▸ y.2)

theorem disjointAdj_iff {r : R} (x y : V r) :
    disjointAdj G ⟨r,x⟩ ⟨r,y⟩ ↔ (G r).Adj x y := by
  constructor
  · rintro ⟨h,hxy⟩
    exact hxy
  · intro h
    exact ⟨rfl,h⟩

@[instance_reducible] def historyGraphStructure :
    (HistoryGraphLanguage C).Structure (Σ r,V r) where
  funMap := fun {_} f => f.elim
  RelMap := fun {_} f a => match f with
    | .edge => disjointAdj G (a 0) (a 1)
    | .label d => lab (a 0).1 (a 0).2 = d

def graphEdgeFormula : (HistoryGraphLanguage C).Formula (Fin 2) :=
  Relations.formula₂ (L := HistoryGraphLanguage C) HistoryGraphPred.edge (Term.var 0) (Term.var 1)

theorem readGraphEdge (x y : Σ r,V r) :
    @readBinary (HistoryGraphLanguage C) _ (historyGraphStructure G lab) graphEdgeFormula x y ↔
      disjointAdj G x y := by
  letI := historyGraphStructure G lab
  unfold readBinary graphEdgeFormula
  rw [Formula.realize_rel₂]
  rfl

variable [Nonempty (Σ r,V r)] (S : R → Set (BlockSlot P)) (slotIso : ∀ r, S r ≃ V r)

noncomputable def disjointGraphBlocks :
    letI := historyGraphStructure G lab
    OrderedBlocks (HistoryGraphLanguage C) (Σ r,V r) R P := by
  letI := historyGraphStructure G lab
  exact {
    model := fun _ => Theory.ModelType.of ((HistoryGraphLanguage C).completeTheory (Σ r,V r)) (Σ r,V r)
    present := S
    tuple := fun r x => ⟨r,slotIso r x⟩
  }

/-- Names with the actual edges they share in some guest. This is an
isometric common graph; the additional valency bound is a separate
counting condition on the stages which generated its names. -/
theorem graph_history_isometric (B₀ : Cardinal.{u}) (hκ : ℵ₀ ≤ B₀)
    (hL : (HistoryGraphLanguage C).card ≤ B₀) (hW : #W ≤ B₀)
    (hLocal : ∀ i, ∃ μ : Cardinal.{u},
      ℵ₀ ≤ μ ∧ (HistoryGraphLanguage C).card ≤ μ ∧ #(PrefixSlot P i) ≤ μ ∧ 2 ^ μ ≤ B₀) :
    letI := historyGraphStructure G lab
    let B := disjointGraphBlocks G lab S slotIso
    ∃ H : SimpleGraph B.Names, #B.Names ≤ B₀ ∧
      ∀ r, ∃ f : V r ↪ B.Names, ∀ x y, H.edist (f x) (f y) = (G r).edist x y := by
  classical
  letI := historyGraphStructure G lab
  let B := disjointGraphBlocks G lab S slotIso
  let ρ : (HistoryGraphLanguage C).Formula (Fin 2) := graphEdgeFormula
  obtain ⟨N,e,_,hAll⟩ := B.exists_block_history_small.{u,u,0} hκ hL hW hLocal
  have hEval (r : R) (φ : (HistoryGraphLanguage C).Formula (Fin 2)) (a : Fin 2 → B.present r) :=
    hAll r _ φ a
  have hi (r : R) : Injective (B.tuple r) := by
    intro a b hab
    exact (slotIso r).injective (eq_of_heq (Sigma.mk.inj_iff.mp hab).2)
  have hC (r : R) (a : B.present r) (y : B.model r)
      (h : readBinary ρ (B.tuple r a) y) : ∃ b, B.tuple r b = y := by
    change @readBinary (HistoryGraphLanguage C) _ (historyGraphStructure G lab)
      ρ ⟨r,slotIso r a⟩ y at h
    obtain ⟨s,b⟩ := y
    obtain ⟨hrs,_⟩ := (readGraphEdge G lab _ _).mp h
    simp only at hrs
    subst s
    exact ⟨(slotIso r).symm b, by change Sigma.mk r (slotIso r ((slotIso r).symm b)) = _; simp⟩
  have he (r : R) (a b : B.present r) :
      readBinary ρ (B.tuple r a) (B.tuple r b) ↔ (G r).Adj (slotIso r a) (slotIso r b) :=
    (readGraphEdge G lab _ _).trans (disjointAdj_iff G _ _)
  let H : SimpleGraph B.Names := {
    Adj := B.edgeOnNames ρ
    symm := by
      constructor
      intro x y h
      obtain ⟨r,a,b,rfl,rfl,h⟩ := h
      exact ⟨r,b,a,rfl,rfl,(he r b a).mpr ((G r).adj_symm ((he r a b).mp h))⟩
    loopless := by
      constructor
      intro x h
      obtain ⟨r,a,b,ha,hb,h⟩ := h
      have hab := B.tuple_name_injective e hEval r (hi r) (ha.trans hb.symm)
      subst b
      exact (G r).loopless.irrefl _ ((he r a a).mp h)
  }
  refine ⟨H,B.names_card_of_local_bounds hκ hW hLocal,?_⟩
  intro r
  let f : V r ↪ B.Names := {
    toFun x := B.name r ((slotIso r).symm x)
    inj' := (B.tuple_name_injective e hEval r (hi r)).comp (slotIso r).symm.injective
  }
  refine ⟨f,edist_eq_of_walk_lengths (G r) H f ?_⟩
  intro n x y
  let a := (slotIso r).symm x
  let b := (slotIso r).symm y
  have hh := B.name_finiteWalk_iff e hEval ρ r (hi r) (hC r) n a b
  change FiniteWalk H.Adj n (B.name r a) (B.name r b) ↔ _
  refine hh.trans ⟨?_ ,?_⟩
  · intro p
    simpa [a,b] using FiniteWalk.map (slotIso r) (fun x y => (he r x y).mp) p
  · intro p
    refine FiniteWalk.map (slotIso r).symm (fun x y h => (he r _ _).mpr ?_) p
    simpa only [Equiv.apply_symm_apply] using h

end DisjointGraph
end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.graph_history_isometric

namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
universe u r
namespace OrderedBlocks

variable {L : Language.{u,u}} {M₀ W : Type u} {R : Type r} [L.Structure M₀] [LinearOrder W]
variable {P : W → Type u} (B : OrderedBlocks L M₀ R P)
variable {N : (L.completeTheory M₀).ModelType.{u,u,u}} (e : B.Names → N)
variable (hEval : ∀ (r : R) (φ : L.Formula (Fin 2)) (a : Fin 2 → B.present r),
  φ.Realize (fun x => e (B.name r (a x))) ↔ φ.Realize (fun x => B.tuple r (a x)))

include hEval

/-- All neighbors whose birth is no later than the given name's birth
are already represented by neighbors in its own row. The earlier
neighbor bound thus comes from the actual typed prefix, not from
the number of possible earlier names. -/
theorem earlier_neighbor_in_row (ρ : L.Formula (Fin 2)) (r : R) (a : B.present r)
    (y : B.Names) (hy : B.edgeOnNames ρ (B.name r a) y) (hEarly : y.val.1 ≤ a.val.1) :
    ∃ b : B.present r, B.name r b = y ∧ (birthSlot y.val).1 = b.val.1 ∧
      readBinary ρ (B.tuple r a) (B.tuple r b) := by
  let x := B.name r a
  obtain ⟨t,c,d,hcx,hdy,hcd⟩ := hy
  have hcr : B.rawName r a.val = B.rawName t c.val := congrArg Subtype.val hcx.symm
  have heq : c.val = a.val := by
    have hs := congrArg birthSlot hcr.symm
    simpa only [rawName_slot] using hs
  have hprefix := B.prefix_eq_of_rawName (show B.rawName r a.val = B.rawName t a.val from heq ▸ hcr)
  have hpy : birthSlot y.val ∈ B.present t :=
    (B.visible_present (show y ∈ B.family.visible t from ⟨d,hdy⟩)).1
  let z : PrefixSlot P a.val.1 := ⟨birthSlot y.val,hEarly⟩
  have hZ : z ∈ B.prefixShape t a.val.1 := hpy
  rw [← hprefix.1] at hZ
  let b : B.present r := ⟨birthSlot y.val,hZ⟩
  have hEq : B.name r b = y := by
    apply Subtype.ext
    exact (B.name_eq_at_earlier (birthSlot y.val) hEarly hprefix.1 hprefix.2).trans
      (B.visible_present (show y ∈ B.family.visible t from ⟨d,hdy⟩)).2
  refine ⟨b,hEq,rfl,(B.pair_realize e hEval r ρ a b).mp ?_⟩
  rw [hEq]
  exact B.edgeOnNames_realize e hEval ρ _ _ ⟨t,c,d,hcx,hdy,hcd⟩

theorem earlier_neighbors_card_le (ρ : L.Formula (Fin 2)) (r : R) (a : B.present r) :
    #({y : B.Names // B.edgeOnNames ρ (B.name r a) y ∧ y.val.1 ≤ a.val.1}) ≤
      #({b : B.present r // readBinary ρ (B.tuple r a) (B.tuple r b)}) := by
  classical
  let Z := {y : B.Names // B.edgeOnNames ρ (B.name r a) y ∧ y.val.1 ≤ a.val.1}
  let Q := {b : B.present r // readBinary ρ (B.tuple r a) (B.tuple r b)}
  have he (y : Z) := B.earlier_neighbor_in_row e hEval ρ r a y.val y.property.1 y.property.2
  let f (y : Z) : Q := ⟨Classical.choose (he y),(Classical.choose_spec (he y)).2.2⟩
  apply Cardinal.mk_le_of_injective (f := f)
  intro x y hxy
  apply Subtype.ext
  have hx := (Classical.choose_spec (he x)).1
  have hy := (Classical.choose_spec (he y)).1
  exact hx.symm.trans ((congrArg (fun b : Q => B.name r b.val) hxy).trans hy)

end OrderedBlocks
end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.OrderedBlocks.earlier_neighbors_card_le

namespace InvariantsUniversality.ModelHistory
open Cardinal Ordinal Function Set
open scoped Cardinal Ordinal
open Order

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- The literal rank enumeration for one guest: vertices and each individual
star carry their cardinal-order enumerations. Only the displayed upper
bound on each neighbor index and the injectivity are used. -/
structure RankedGuest (G : SimpleGraph V) (κ : Cardinal.{u}) where
  vertex : V → Ordinal.{u}
  vertex_inj : Injective vertex
  vertex_lt : ∀ x, vertex x < κ.ord
  neighbor : (x : V) → G.neighborSet x → Ordinal.{u}
  neighbor_inj : ∀ x, Injective (neighbor x)
  neighbor_lt : ∀ x y, neighbor x y < (#(G.neighborSet x)).ord

namespace RankedGuest
variable {G} {κ θ : Cardinal.{u}} (Q : RankedGuest G κ)

inductive Before (Q : RankedGuest G κ) (i : Ordinal.{u}) : V → Prop
  | seed {x} : Q.vertex x < i → Before Q i x
  | step {x y} (a : G.Adj x y) : Before Q i x → Q.neighbor x ⟨y,a⟩ < i → Before Q i y

theorem Before.mono {i j : Ordinal.{u}} {x : V} (h : Before Q i x) (hij : i ≤ j) :
    Before Q j x := by
  induction h with
  | seed p => exact .seed (p.trans_le hij)
  | step a _ p ih => exact .step a ih (p.trans_le hij)


/-- Least closure under all retained rank-bounded neighbor steps. -/
theorem Before.le_closed {i : Ordinal.{u}} {S : Set V}
    (hSeed : ∀ x, Q.vertex x < i → x ∈ S)
    (hStep : ∀ x y (a : G.Adj x y), x ∈ S → Q.neighbor x ⟨y,a⟩ < i → y ∈ S) :
    {x | Q.Before i x} ⊆ S := by
  intro x hx
  change Q.Before i x at hx
  induction hx with
  | seed h => exact hSeed _ h
  | step a _ h ih => exact hStep _ _ a ih h

noncomputable def ordinalRead {A : Type u} (f : A → Ordinal.{u}) (z : Ordinal.{u}) : Option A := by
  classical
  exact if h : z ∈ range f then some (Classical.choose h) else none

theorem ordinalRead_at {A : Type u} {f : A → Ordinal.{u}} (hf : Injective f) (a : A) :
    ordinalRead f (f a) = some a := by
  classical
  have h : f a ∈ range f := ⟨a,rfl⟩
  exact (dite_eq_left h).trans (congrArg some (hf (Classical.choose_spec h)))

noncomputable def readStep {i : Ordinal.{u}} (s : Option V) (k : i.ToType) : Option V :=
  match s with
  | none => ordinalRead Q.vertex (Ordinal.ToType.toOrd k).val
  | some x => (ordinalRead (Q.neighbor x) (Ordinal.ToType.toOrd k).val).map Subtype.val

theorem before_has_finite_name {i : Ordinal.{u}} {x : V} (h : Q.Before i x) :
    ∃ l : List i.ToType, l.foldl (Q.readStep (i := i)) none = some x := by
  induction h with
  | seed p =>
    let k : i.ToType := Ordinal.ToType.mk ⟨_,p⟩
    refine ⟨[k],?_⟩
    change ordinalRead Q.vertex (Ordinal.ToType.toOrd k).val = _
    simpa only [k,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using ordinalRead_at Q.vertex_inj _
  | step hxy hy p ih =>
    obtain ⟨l,hl⟩ := ih
    let k : i.ToType := Ordinal.ToType.mk ⟨_,p⟩
    refine ⟨l ++ [k],?_⟩
    rw [List.foldl_append,hl]
    change (ordinalRead (Q.neighbor _) (Ordinal.ToType.toOrd k).val).map Subtype.val = _
    have hx := ordinalRead_at (Q.neighbor_inj _) ⟨_,hxy⟩
    simp only [k,Ordinal.ToType.toOrd,OrderIso.symm_apply_apply,Option.map_some,hx]

theorem before_card_le {i : Ordinal.{u}} (hi : ℵ₀ ≤ i.card) :
    #({x : V // Q.Before i x}) ≤ i.card := by
  classical
  let A := {x : V // Q.Before i x}
  let f (x : A) := Classical.choose (Q.before_has_finite_name x.property)
  have he (x : A) : (f x).foldl (Q.readStep (i := i)) none = some x.val :=
    Classical.choose_spec (Q.before_has_finite_name x.property)
  have hf : Injective f := by
    intro x y h
    apply Subtype.ext
    apply Option.some.inj
    exact (he x).symm.trans ((congrArg (fun l : List i.ToType => l.foldl Q.readStep none) h).trans (he y))
  refine (Cardinal.mk_le_of_injective hf).trans ((Cardinal.mk_list_le_max _).trans ?_)
  simpa only [Cardinal.mk_toType] using (max_le hi (show i.card ≤ i.card from le_rfl))

/-- Every genuine closure witness mentions finitely many ranks. Thus it
is already present at the initial stage or just one past a smaller rank. -/
theorem before_compress {i : Ordinal.{u}} (base : Ordinal.{u}) {x : V} (h : Q.Before i x) :
    ∃ j < i, Q.Before (max base (succ j)) x := by
  induction h with
  | seed p =>
    exact ⟨_,p,.seed ((lt_succ _).trans_le (le_max_right _ _))⟩
  | step hxy hy p ih =>
    obtain ⟨a,ha,hw⟩ := ih
    let b := max a (Q.neighbor _ ⟨_,hxy⟩)
    refine ⟨b,max_lt_iff.mpr ⟨ha,p⟩,.step hxy ?_ ?_⟩
    · exact Before.mono Q hw (max_le_max le_rfl (succ_mono (le_max_left _ _)))
    · exact ((le_max_right _ _ : Q.neighbor _ _ ≤ b).trans_lt (lt_succ _)).trans_le (le_max_right _ _)


/-- The increasing filtration is continuous at proper limit stages. -/
theorem before_at_limit {i : Ordinal.{u}} (hi : IsSuccLimit i) (x : V) :
    Q.Before i x ↔ ∃ j < i, Q.Before j x := by
  constructor
  · intro h
    obtain ⟨j,hj,hQ⟩ := Q.before_compress 0 h
    exact ⟨succ j,hi.succ_lt hj,by simpa only [max_eq_right (show 0 ≤ succ j from bot_le)] using hQ⟩
  · rintro ⟨j,hj,h⟩
    exact Before.mono Q h hj.le

def admissibleStage (Q : RankedGuest G κ) (θ : Cardinal.{u}) (x : V) : Set Ordinal.{u} :=
  {i | θ.ord ≤ i ∧ i < κ.ord ∧ Q.Before i x}

theorem admissibleStage_nonempty (hκ : ℵ₀ ≤ κ) (hθκ : θ < κ) (x : V) :
    (Q.admissibleStage θ x).Nonempty := by
  let i := max θ.ord (succ (Q.vertex x))
  have hi : i < κ.ord := max_lt_iff.mpr
    ⟨Cardinal.ord_lt_ord.mpr hθκ,(Cardinal.isSuccLimit_ord hκ).succ_lt (Q.vertex_lt x)⟩
  exact ⟨i,le_max_left _ _,hi,.seed ((lt_succ _).trans_le (le_max_right _ _))⟩

noncomputable def birth (Q : RankedGuest G κ) (θ : Cardinal.{u}) (x : V) : Ordinal.{u} :=
  sInf (Q.admissibleStage θ x)

theorem birth_admissible (hκ : ℵ₀ ≤ κ) (hθκ : θ < κ) (x : V) :
    Q.birth θ x ∈ Q.admissibleStage θ x :=
  csInf_mem (Q.admissibleStage_nonempty hκ hθκ x)

theorem birth_le {x : V} {i : Ordinal.{u}} (hi : i ∈ Q.admissibleStage θ x) :
    Q.birth θ x ≤ i := csInf_le (OrderBot.bddBelow _) hi

theorem birth_at_or_succ (hκ : ℵ₀ ≤ κ) (hθκ : θ < κ) (x : V) :
    Q.birth θ x = θ.ord ∨ ∃ j, θ.ord ≤ j ∧ Q.birth θ x = succ j := by
  obtain ⟨hbase,hκ',hb⟩ := Q.birth_admissible hκ hθκ x
  obtain ⟨j,hj,hc⟩ := Q.before_compress θ.ord hb
  have hw : max θ.ord (succ j) ≤ Q.birth θ x := max_le hbase (succ_le_of_lt hj)
  have heq : Q.birth θ x = max θ.ord (succ j) :=
    le_antisymm (Q.birth_le ⟨le_max_left _ _,hw.trans_lt hκ',hc⟩) hw
  by_cases he : Q.birth θ x = θ.ord
  · exact Or.inl he
  · have hlt : θ.ord < succ j := by
      by_contra! hn
      exact he (heq.trans (max_eq_left hn))
    exact Or.inr ⟨j,le_of_lt_succ hlt,heq.trans (max_eq_right hlt.le)⟩

/-- If a neighbor is born later, it is born at a successor stage j+1 with
the predecessor's cardinality strictly smaller than the original degree.
This is the literal edge cutoff, including vertices of degree κ. -/
theorem late_neighbor_birth (hκ : ℵ₀ ≤ κ) (hθκ : θ < κ) {x y : V}
    (h : G.Adj x y) (hlate : Q.birth θ x < Q.birth θ y) :
    ∃ j, θ.ord ≤ j ∧ Q.birth θ x ≤ j ∧ Q.birth θ y = succ j ∧ j.card < #(G.neighborSet x) := by
  obtain ⟨hbx,hxκ,hx⟩ := Q.birth_admissible hκ hθκ x
  have hy := Q.birth_admissible hκ hθκ y
  rcases Q.birth_at_or_succ hκ hθκ y with he | ⟨j,hθj,he⟩
  · exact (not_lt_of_ge hbx (he ▸ hlate)).elim
  · have hxj : Q.birth θ x ≤ j := le_of_lt_succ (he ▸ hlate)
    refine ⟨j,hθj,hxj,he,?_⟩
    by_contra! hdeg
    have hn : Q.neighbor x ⟨y,h⟩ < j :=
      (Q.neighbor_lt _ _).trans_le ((Cardinal.ord_le_ord.mpr hdeg).trans (Cardinal.ord_card_le j))
    have hjκ : j < κ.ord := (lt_succ j).trans (he ▸ hy.2.1)
    have hj : j ∈ Q.admissibleStage θ y := ⟨hθj,hjκ,.step h (Before.mono Q hx hxj) hn⟩
    exact (not_le_of_gt (lt_succ j)) (he ▸ Q.birth_le hj)

end RankedGuest
end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.RankedGuest.before_card_le
#print axioms InvariantsUniversality.ModelHistory.RankedGuest.late_neighbor_birth


namespace InvariantsUniversality.ModelHistory
open Cardinal Ordinal Function Set
open scoped Cardinal Ordinal
open Order

universe u
variable {V : Type u} {G : SimpleGraph V} {κ θ : Cardinal.{u}}

noncomputable def RankedGuest.of_smallGraph (G : SimpleGraph V) {κ : Cardinal.{u}} (hV : #V ≤ κ) :
    RankedGuest G κ := by
  classical
  let f : V ≃ (#V).ord.ToType := Classical.choice (Cardinal.eq.mp (by simp))
  let e (x : V) : G.neighborSet x ≃ (#(G.neighborSet x)).ord.ToType :=
    Classical.choice (Cardinal.eq.mp (by simp))
  refine ⟨fun x => (Ordinal.ToType.toOrd (f x)).val,?_ ,fun x =>
    (Ordinal.ToType.toOrd (f x)).property.trans_le (Cardinal.ord_le_ord.mpr hV),
    fun x y => (Ordinal.ToType.toOrd (e x y)).val,?_ ,fun x y => (Ordinal.ToType.toOrd (e x y)).property⟩
  · exact Subtype.val_injective.comp (Ordinal.ToType.mk.symm.injective.comp f.injective)
  · intro x
    exact Subtype.val_injective.comp (Ordinal.ToType.mk.symm.injective.comp (e x).injective)

abbrev TailStage (κ θ : Cardinal.{u}) :=
  {i : κ.ord.ToType // θ.ord ≤ (Ordinal.ToType.toOrd i).val}

noncomputable abbrev stageOrd (i : TailStage κ θ) : Ordinal.{u} :=
  (Ordinal.ToType.toOrd i.val).val

theorem stageOrd_injective : Injective (stageOrd (κ := κ) (θ := θ)) :=
  Subtype.val_injective.comp (Ordinal.ToType.mk.symm.injective.comp Subtype.val_injective)

theorem stageOrd_le_iff (a b : TailStage κ θ) : stageOrd a ≤ stageOrd b ↔ a ≤ b :=
  Ordinal.ToType.mk.symm.le_iff_le

theorem aleph0_le_stageCard (hθ : ℵ₀ ≤ θ) (i : TailStage κ θ) :
    ℵ₀ ≤ (stageOrd i).card := hθ.trans (Cardinal.ord_le.mp i.property)

theorem stageCard_lt (i : TailStage κ θ) : (stageOrd i).card < κ :=
  Cardinal.lt_ord.mp (Ordinal.ToType.toOrd i.val).property

theorem stageType_card : #(TailStage κ θ) ≤ κ :=
  (Cardinal.mk_subtype_le _).trans_eq (by simp)

theorem card_succ_ordinal_of_infinite {i : Ordinal.{u}} (hi : ℵ₀ ≤ i.card) :
    (succ i).card = i.card := by
  rw [succ_eq_add_one,Ordinal.card_add_one,Cardinal.add_eq_left hi (one_le_aleph0.trans hi)]

theorem Iic_tailStage_card (hθ : ℵ₀ ≤ θ) (i : TailStage κ θ) :
    #(Iic i) ≤ (stageOrd i).card := by
  let f (x : Iic i) : (succ (stageOrd i)).ToType :=
    Ordinal.ToType.mk ⟨stageOrd x.val,lt_succ_of_le ((stageOrd_le_iff _ _).mpr x.property)⟩
  have hf : Injective f := by
    intro x y h
    apply Subtype.ext
    apply stageOrd_injective
    have hh : (⟨stageOrd x.val,lt_succ_of_le ((stageOrd_le_iff _ _).mpr x.property)⟩ : Iio (succ (stageOrd i))) =
        ⟨stageOrd y.val,lt_succ_of_le ((stageOrd_le_iff _ _).mpr y.property)⟩ :=
      (Ordinal.ToType.mk (o := succ (stageOrd i))).injective h
    exact congrArg (fun z : Iio (succ (stageOrd i)) => z.val) hh
  exact (Cardinal.mk_le_of_injective hf).trans_eq
    ((Cardinal.mk_toType _).trans (card_succ_ordinal_of_infinite (aleph0_le_stageCard hθ i)))

namespace RankedGuest
variable (Q : RankedGuest G κ) (hκ : ℵ₀ ≤ κ) (hθκ : θ < κ)

noncomputable def stageOf (x : V) : TailStage κ θ :=
  ⟨Ordinal.ToType.mk ⟨Q.birth θ x,(Q.birth_admissible hκ hθκ x).2.1⟩,
    by simpa only [Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using (Q.birth_admissible hκ hθκ x).1⟩

theorem stageOrd_stageOf (x : V) : stageOrd (Q.stageOf hκ hθκ x) = Q.birth θ x := by
  change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨Q.birth θ x,(Q.birth_admissible hκ hθκ x).2.1⟩)).val = _
  rw [OrderIso.symm_apply_apply]

def AtStage (i : TailStage κ θ) : Set V := {x | Q.stageOf hκ hθκ x = i}

theorem atStage_card_le (hθ : ℵ₀ ≤ θ) (i : TailStage κ θ) :
    #(Q.AtStage hκ hθκ i) ≤ (stageOrd i).card := by
  let f (x : Q.AtStage hκ hθκ i) : {v : V // Q.Before (stageOrd i) v} :=
    ⟨x.val,by
      have he := congrArg stageOrd x.property
      rw [stageOrd_stageOf] at he
      exact he ▸ (Q.birth_admissible hκ hθκ x.val).2.2⟩
  exact (Cardinal.mk_le_of_injective (f := f) (fun _ _ he => Subtype.ext (congrArg (fun z : {v : V // Q.Before (stageOrd i) v} => z.val) he))).trans
    (Q.before_card_le (aleph0_le_stageCard hθ i))

noncomputable def stageOrder (i : TailStage κ θ) :
    Q.AtStage hκ hθκ i ≃ (#(Q.AtStage hκ hθκ i)).ord.ToType :=
  Classical.choice (Cardinal.eq.mp (by simp))

/-- Enumerate each new block by its own initial cardinal ordinal inside
the stage capacity. Its occupied shape is therefore exactly its length. -/
noncomputable def stageSlots (hθ : ℵ₀ ≤ θ) (i : TailStage κ θ) :
    Q.AtStage hκ hθκ i ↪ (stageOrd i).ToType := by
  let e := Q.stageOrder hκ hθκ i
  have hle : (#(Q.AtStage hκ hθκ i)).ord ≤ stageOrd i :=
    Cardinal.ord_le.mpr (Q.atStage_card_le hκ hθκ hθ i)
  let f (x : Q.AtStage hκ hθκ i) : (stageOrd i).ToType :=
    Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd (e x)).val,(Ordinal.ToType.toOrd (e x)).property.trans_le hle⟩
  refine ⟨f,fun a b h => e.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext ?_))⟩
  have he := (Ordinal.ToType.mk (o := stageOrd i)).injective h
  exact congrArg (fun z : Iio (stageOrd i) => z.val) he

theorem stageSlots_image_initial (hθ : ℵ₀ ≤ θ) (i : TailStage κ θ) (b : (stageOrd i).ToType) :
    b ∈ range (Q.stageSlots hκ hθκ hθ i) ↔
      (Ordinal.ToType.toOrd b).val < (#(Q.AtStage hκ hθκ i)).ord := by
  let e := Q.stageOrder hκ hθκ i
  constructor
  · rintro ⟨a,rfl⟩
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd (e a)).val,_⟩)).val < _
    rw [OrderIso.symm_apply_apply]
    exact (Ordinal.ToType.toOrd (e a)).property
  · intro h
    let a := e.symm (Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd b).val,h⟩)
    refine ⟨a,?_⟩
    change Ordinal.ToType.mk _ = b
    have he := e.apply_symm_apply (Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd b).val,h⟩)
    have hv : (Ordinal.ToType.toOrd (e a)).val = (Ordinal.ToType.toOrd b).val := by
      rw [show e a = _ from he]
      exact congrArg Subtype.val (OrderIso.symm_apply_apply Ordinal.ToType.mk _)
    exact ((congrArg Ordinal.ToType.mk (Subtype.ext hv)).trans (Ordinal.ToType.mk.apply_symm_apply b))

noncomputable def encodeBlockSlot (hθ : ℵ₀ ≤ θ) (x : V) :
    Σ i : TailStage κ θ, (stageOrd i).ToType :=
  ⟨Q.stageOf hκ hθκ x,Q.stageSlots hκ hθκ hθ _ ⟨x,rfl⟩⟩

theorem encodeBlockSlot_injective (hθ : ℵ₀ ≤ θ) : Injective (Q.encodeBlockSlot hκ hθκ hθ) := by
  intro x y h
  have hh := Sigma.mk.inj_iff.mp h
  have he : Q.stageOf hκ hθκ x = Q.stageOf hκ hθκ y := hh.1
  have hs : (⟨x,he⟩ : Q.AtStage hκ hθκ (Q.stageOf hκ hθκ y)) =
      ⟨y,rfl⟩ := by
    apply (Q.stageSlots hκ hθκ hθ (Q.stageOf hκ hθκ y)).injective
    have hd (i : TailStage κ θ) (hi : Q.stageOf hκ hθκ x = i) :
        HEq (Q.stageSlots hκ hθκ hθ (Q.stageOf hκ hθκ x) ⟨x,rfl⟩)
          (Q.stageSlots hκ hθκ hθ i ⟨x,hi⟩) := by cases hi; rfl
    exact eq_of_heq ((hd _ he).symm.trans hh.2)
  exact congrArg Subtype.val hs


theorem encodeBlockSlot_eq_at_stage (hθ : ℵ₀ ≤ θ) (x : V) (i : TailStage κ θ)
    (h : Q.stageOf hκ hθκ x = i) :
    Q.encodeBlockSlot hκ hθκ hθ x = ⟨i,Q.stageSlots hκ hθκ hθ i ⟨x,h⟩⟩ := by
  cases h
  rfl

theorem encodeBlockSlot_image_initial (hθ : ℵ₀ ≤ θ) (i : TailStage κ θ) (b : (stageOrd i).ToType) :
    (⟨i,b⟩ : Σ j : TailStage κ θ, (stageOrd j).ToType) ∈ range (Q.encodeBlockSlot hκ hθκ hθ) ↔
      (Ordinal.ToType.toOrd b).val < (#(Q.AtStage hκ hθκ i)).ord := by
  rw [← Q.stageSlots_image_initial hκ hθκ hθ i b]
  constructor
  · rintro ⟨x,hx⟩
    have hi : Q.stageOf hκ hθκ x = i := congrArg Sigma.fst hx
    have hh := (Q.encodeBlockSlot_eq_at_stage hκ hθκ hθ x i hi).symm.trans hx
    exact ⟨⟨x,hi⟩,eq_of_heq (Sigma.mk.inj_iff.mp hh).2⟩
  · rintro ⟨x,hx⟩
    exact ⟨x.val,(Q.encodeBlockSlot_eq_at_stage hκ hθκ hθ x.val i x.property).trans
      (congrArg (Sigma.mk i) hx)⟩

end RankedGuest
end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.RankedGuest.encodeBlockSlot_injective
#print axioms InvariantsUniversality.ModelHistory.RankedGuest.encodeBlockSlot_image_initial


namespace InvariantsUniversality.ModelHistory
open Cardinal Ordinal Function Set
open scoped Cardinal Ordinal
open Order

universe u
variable {κ θ d : Cardinal.{u}}

abbrev DegreePalette (α : Ordinal.{u}) : Type u := (succ (ω + α)).ToType

noncomputable def degreeTag {α : Ordinal.{u}} {d : Cardinal.{u}} (h : d ≤ ℵ_ α) : DegreePalette α :=
  Ordinal.ToType.mk ⟨Cardinal.preAleph.symm d,lt_succ_of_le (by
    have hn := Cardinal.preAleph.symm.monotone h
    simpa only [Cardinal.preAleph_symm_aleph] using hn)⟩

theorem degreeTag_inj {α : Ordinal.{u}} {d e : Cardinal.{u}}
    (hd : d ≤ ℵ_ α) (he : e ≤ ℵ_ α) (h : degreeTag hd = degreeTag he) : d = e := by
  apply Cardinal.preAleph.symm.injective
  have hh : (⟨Cardinal.preAleph.symm d,lt_succ_of_le (by
      simpa only [Cardinal.preAleph_symm_aleph] using Cardinal.preAleph.symm.monotone hd)⟩ :
      Iio (succ (ω + α))) = ⟨Cardinal.preAleph.symm e,lt_succ_of_le (by
      simpa only [Cardinal.preAleph_symm_aleph] using Cardinal.preAleph.symm.monotone he)⟩ :=
    (Ordinal.ToType.mk (o := succ (ω + α))).injective h
  exact congrArg (fun x : Iio (succ (ω + α)) => x.val) hh

theorem degreePalette_card_le (α : Ordinal.{u}) {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (hα : α.card ≤ θ) : #(DegreePalette α) ≤ θ := by
  rw [DegreePalette,Cardinal.mk_toType,succ_eq_add_one,Ordinal.card_add_one,
    Ordinal.card_add,Ordinal.card_omega0]
  exact (add_le_add ((add_le_add hθ hα).trans_eq (Cardinal.add_eq_left hθ le_rfl))
    (one_le_aleph0.trans hθ)).trans_eq (Cardinal.add_eq_left hθ le_rfl)

def LateStage (κ θ d : Cardinal.{u}) : Type u :=
  {i : TailStage κ θ // ∃ j : Ordinal.{u}, θ.ord ≤ j ∧ stageOrd i = succ j ∧ j.card < d}

theorem lateStage_card_le : #(LateStage κ θ d) ≤ d := by
  classical
  let j (x : LateStage κ θ d) := Classical.choose x.property
  have hj (x : LateStage κ θ d) := Classical.choose_spec x.property
  let f (x : LateStage κ θ d) : d.ord.ToType := Ordinal.ToType.mk ⟨j x,Cardinal.lt_ord.mpr (hj x).2.2⟩
  have hf : Injective f := by
    intro x y he
    have hh : (⟨j x,Cardinal.lt_ord.mpr (hj x).2.2⟩ : Iio d.ord) =
        ⟨j y,Cardinal.lt_ord.mpr (hj y).2.2⟩ := Ordinal.ToType.mk.injective he
    have hJ := congrArg (fun v : Iio d.ord => v.val) hh
    exact Subtype.ext (stageOrd_injective ((hj x).2.1.trans ((congrArg succ hJ).trans (hj y).2.1.symm)))
  exact (Cardinal.mk_le_of_injective hf).trans_eq (by simp)

theorem lateStage_isEmpty_of_finite (hθ : ℵ₀ ≤ θ) (hd : d < ℵ₀) : IsEmpty (LateStage κ θ d) := by
  constructor
  rintro ⟨i,j,hij,hEq,hj⟩
  exact (not_lt_of_ge (hθ.trans (Cardinal.ord_le.mp hij))) (hj.trans hd)

theorem lateStage_pow_le_of_gch (hθ : ℵ₀ ≤ θ)
    (hGCH : ∀ μ : Cardinal.{u}, θ ≤ μ → μ < κ → 2 ^ μ = succ μ)
    (i : LateStage κ θ d) : 2 ^ (stageOrd i.val).card ≤ d := by
  obtain ⟨j,hθj,he,hj⟩ := i.property
  have hμ : θ ≤ j.card := Cardinal.ord_le.mp hθj
  have hc : (stageOrd i.val).card = j.card := by
    rw [he,card_succ_ordinal_of_infinite (hθ.trans hμ)]
  have hκ : j.card < κ := hc ▸ stageCard_lt i.val
  rw [hc,hGCH _ hμ hκ]
  exact succ_le_of_lt hj

theorem cardinal_of_bounded_fibers {A I : Type u} {d : Cardinal.{u}} (h : ℵ₀ ≤ d)
    (f : A → I) (hI : #I ≤ d) (hFib : ∀ i, #({a : A // f a = i}) ≤ d) : #A ≤ d := by
  let g (a : A) : Σ i : I, {a : A // f a = i} := ⟨f a,a,rfl⟩
  have hg : Injective g := by
    intro a b hab
    exact congrArg (fun x => x.2.val) hab
  refine (Cardinal.mk_le_of_injective hg).trans ?_
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ (fun _ => d) hFib).trans (by
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hI (show d ≤ d from le_rfl)).trans_eq
      (Cardinal.mul_eq_left h le_rfl (ne_of_gt (aleph0_pos.trans_le h))))

end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.lateStage_pow_le_of_gch


namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Cardinal Ordinal Function Set
open scoped FirstOrder Cardinal Ordinal
open Order

universe u
section NamedGraph
variable {W R C : Type u} [LinearOrder W] {P : W → Type u}
variable {V : R → Type u} (G : ∀ r, SimpleGraph (V r)) (lab : ∀ r, V r → C)
variable [Nonempty (Σ r,V r)] (S : R → Set (BlockSlot P)) (slotIso : ∀ r, S r ≃ V r)
theorem graph_history_named (B₀ : Cardinal.{u}) (hκ : ℵ₀ ≤ B₀)
    (hL : (HistoryGraphLanguage C).card ≤ B₀) (hW : #W ≤ B₀)
    (hLocal : ∀ i, ∃ μ : Cardinal.{u},
      ℵ₀ ≤ μ ∧ (HistoryGraphLanguage C).card ≤ μ ∧ #(PrefixSlot P i) ≤ μ ∧ 2 ^ μ ≤ B₀) :
    letI := historyGraphStructure G lab
    let B := disjointGraphBlocks G lab S slotIso
    ∃ H : SimpleGraph B.Names, #B.Names ≤ B₀ ∧
      (∀ x y, H.Adj x y ↔ B.edgeOnNames graphEdgeFormula x y) ∧
      (∀ r t (a : S r) (b : S t), B.name r a = B.name t b →
        lab r (slotIso r a) = lab t (slotIso t b)) ∧
      (∀ r (a : S r), #({y : B.Names // H.Adj (B.name r a) y ∧ y.val.1 ≤ a.val.1}) ≤
        #((G r).neighborSet (slotIso r a))) ∧
      ∀ r, Injective (fun (x : V r) => B.name r ((slotIso r).symm x)) ∧
        ∀ x y, H.edist (B.name r ((slotIso r).symm x)) (B.name r ((slotIso r).symm y)) =
          (G r).edist x y := by
  classical
  letI := historyGraphStructure G lab
  let B := disjointGraphBlocks G lab S slotIso
  let ρ : (HistoryGraphLanguage C).Formula (Fin 2) := graphEdgeFormula
  obtain ⟨N,e,_,hAll⟩ := B.exists_block_history_small.{u,u,0} hκ hL hW hLocal
  have hEval (r : R) (φ : (HistoryGraphLanguage C).Formula (Fin 2)) (a : Fin 2 → B.present r) :=
    hAll r _ φ a
  have hi (r : R) : Injective (B.tuple r) := by
    intro a b hab
    exact (slotIso r).injective (eq_of_heq (Sigma.mk.inj_iff.mp hab).2)
  have hC (r : R) (a : B.present r) (y : B.model r)
      (h : readBinary ρ (B.tuple r a) y) : ∃ b, B.tuple r b = y := by
    change @readBinary (HistoryGraphLanguage C) _ (historyGraphStructure G lab)
      ρ ⟨r,slotIso r a⟩ y at h
    obtain ⟨s,b⟩ := y
    obtain ⟨hrs,_⟩ := (readGraphEdge G lab _ _).mp h
    simp only at hrs
    subst s
    exact ⟨(slotIso r).symm b, by change Sigma.mk r (slotIso r ((slotIso r).symm b)) = _; simp⟩
  have he (r : R) (a b : B.present r) :
      readBinary ρ (B.tuple r a) (B.tuple r b) ↔ (G r).Adj (slotIso r a) (slotIso r b) :=
    (readGraphEdge G lab _ _).trans (disjointAdj_iff G _ _)
  let H : SimpleGraph B.Names := {
    Adj := B.edgeOnNames ρ
    symm := by
      constructor
      intro x y h
      obtain ⟨r,a,b,rfl,rfl,h⟩ := h
      exact ⟨r,b,a,rfl,rfl,(he r b a).mpr ((G r).adj_symm ((he r a b).mp h))⟩
    loopless := by
      constructor
      intro x h
      obtain ⟨r,a,b,ha,hb,h⟩ := h
      have hab := B.tuple_name_injective e hEval r (hi r) (ha.trans hb.symm)
      subst b
      exact (G r).loopless.irrefl _ ((he r a a).mp h)
  }
  refine ⟨H,B.names_card_of_local_bounds hκ hW hLocal,fun _ _ => Iff.rfl,?_ ,?_ ,?_⟩
  · intro r t a b heq
    let c := lab r (slotIso r a)
    let φ : (HistoryGraphLanguage C).Formula Unit :=
      Relations.formula₁ (L := HistoryGraphLanguage C) (HistoryGraphPred.label c) (Term.var ())
    have hf (r : R) (a : S r) :
        φ.Realize (fun _ => e (B.name r a)) ↔ lab r (slotIso r a) = c := by
      refine (hAll r Unit φ (fun _ => a)).trans ?_
      change φ.Realize (fun _ => (⟨r,slotIso r a⟩ : Σ r,V r)) ↔ _
      dsimp only [φ]
      rw [Formula.realize_rel₁]
      rfl
    have hr := (hf r a).mpr (show lab r (slotIso r a) = c by rfl)
    rw [heq] at hr
    exact ((hf t b).mp hr).symm
  · intro r a
    refine (B.earlier_neighbors_card_le e hEval ρ r a).trans ?_
    let f (b : {b : B.present r // readBinary ρ (B.tuple r a) (B.tuple r b)}) :
        (G r).neighborSet (slotIso r a) := ⟨slotIso r b.val,(he r a b.val).mp b.property⟩
    apply Cardinal.mk_le_of_injective (f := f)
    intro x y h
    apply Subtype.ext
    exact (slotIso r).injective (congrArg (fun z : (G r).neighborSet _ => z.val) h)
  intro r
  let f : V r ↪ B.Names := {
    toFun x := B.name r ((slotIso r).symm x)
    inj' := (B.tuple_name_injective e hEval r (hi r)).comp (slotIso r).symm.injective
  }
  refine ⟨f.injective,edist_eq_of_walk_lengths (G r) H f ?_⟩
  intro n x y
  let a := (slotIso r).symm x
  let b := (slotIso r).symm y
  have hh := B.name_finiteWalk_iff e hEval ρ r (hi r) (hC r) n a b
  change FiniteWalk H.Adj n (B.name r a) (B.name r b) ↔ _
  refine hh.trans ⟨?_ ,?_⟩
  · intro p
    simpa [a,b] using FiniteWalk.map (slotIso r) (fun x y => (he r x y).mp) p
  · intro p
    refine FiniteWalk.map (slotIso r).symm (fun x y h => (he r _ _).mpr ?_) p
    simpa only [Equiv.apply_symm_apply] using h

end NamedGraph
end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.graph_history_named


namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Cardinal Ordinal Function Set
open scoped FirstOrder Cardinal Ordinal
open Order

universe u

theorem cardinal_le_split {A : Type u} (p : A → Prop) :
    #A ≤ #({a : A // p a}) + #({a : A // ¬ p a}) := by
  classical
  let f (x : A) : {a : A // p a} ⊕ {a : A // ¬ p a} :=
    if h : p x then Sum.inl ⟨x,h⟩ else Sum.inr ⟨x,h⟩
  have hf : Injective f := by
    intro x y hab
    let g : {a : A // p a} ⊕ {a : A // ¬ p a} → A := Sum.elim Subtype.val Subtype.val
    have he (a : A) : g (f a) = a := by
      dsimp [f]
      split <;> rfl
    exact (he x).symm.trans ((congrArg g hab).trans (he y))
  exact (Cardinal.mk_le_of_injective hf).trans_eq (by simp)

def GraphValentIsometry {A B : Type u} (G : SimpleGraph A) (H : SimpleGraph B) (f : A ↪ B) : Prop :=
  (∀ x y, H.edist (f x) (f y) = G.edist x y) ∧
  (∀ x, #(H.neighborSet (f x)) = #(G.neighborSet x))

/-- Eventual GCH after the palette and the initial block gives an actual
name-graph for the whole family. Each vertex of the resulting host has
exactly the degree of a guest vertex: in particular strict degree
restrictions do not disappear during amalgamation. -/
theorem eventualGCH_valent_family {α : Ordinal.{u}} {θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) (hα : α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (hGCH : ∀ μ : Cardinal.{u}, θ ≤ μ → μ < ℵ_ α → 2 ^ μ = succ μ)
    {R : Type u} {V : R → Type u} [Nonempty (Σ r,V r)]
    (G : ∀ r, SimpleGraph (V r)) (hV : ∀ r, #(V r) ≤ ℵ_ α) :
    ∃ (U : Type u) (H : SimpleGraph U), #U ≤ ℵ_ α ∧
      (∀ x : U, ∃ (r : R) (v : V r), #(H.neighborSet x) = #((G r).neighborSet v)) ∧
      ∀ r, ∃ f : V r ↪ U, GraphValentIsometry (G r) H f := by
  classical
  let κ : Cardinal.{u} := ℵ_ α
  have hκ : ℵ₀ ≤ κ := hθ.trans hθκ.le
  let W := TailStage κ θ
  let P (i : W) := (stageOrd i).ToType
  let C := DegreePalette α
  let Q (r : R) := RankedGuest.of_smallGraph (κ := κ) (G r) (hV r)
  let S (r : R) : Set (BlockSlot P) := range ((Q r).encodeBlockSlot hκ hθκ hθ)
  let E (r : R) : S r ≃ V r :=
    (Equiv.ofInjective ((Q r).encodeBlockSlot hκ hθκ hθ) ((Q r).encodeBlockSlot_injective hκ hθκ hθ)).symm
  have hTag (r : R) (x : V r) : #((G r).neighborSet x) ≤ κ :=
    (Cardinal.mk_subtype_le _).trans (hV r)
  let lab (r : R) (x : V r) : C := degreeTag (hTag r x)
  have hSlot (r : R) (a : S r) : stageOrd a.val.1 = (Q r).birth θ (E r a) := by
    let f := Equiv.ofInjective ((Q r).encodeBlockSlot hκ hθκ hθ) ((Q r).encodeBlockSlot_injective hκ hθκ hθ)
    have he := congrArg (fun z : S r => z.val.1) (f.apply_symm_apply a)
    change (Q r).stageOf hκ hθκ (E r a) = a.val.1 at he
    rw [← he,RankedGuest.stageOrd_stageOf]
  have hLanguage : (HistoryGraphLanguage C).card ≤ θ :=
    historyGraphLanguage_card_le hθ (degreePalette_card_le α hθ hα)
  have hPrefix (i : W) : #(PrefixSlot P i) ≤ (stageOrd i).card :=
    prefixSlot_card_le i (aleph0_le_stageCard hθ i) (Iic_tailStage_card hθ i)
      (fun j hj => (Cardinal.mk_toType _).trans_le (Ordinal.card_le_card ((stageOrd_le_iff _ _).mpr hj)))
  have hLocal (i : W) : ∃ μ : Cardinal.{u}, ℵ₀ ≤ μ ∧
      (HistoryGraphLanguage C).card ≤ μ ∧ #(PrefixSlot P i) ≤ μ ∧ 2 ^ μ ≤ κ := by
    have hi : θ ≤ (stageOrd i).card := Cardinal.ord_le.mp i.property
    exact ⟨_,hθ.trans hi,hLanguage.trans hi,hPrefix i,
      (hGCH _ hi (stageCard_lt i)).trans_le (succ_le_of_lt (stageCard_lt i))⟩
  letI := historyGraphStructure G lab
  let B := disjointGraphBlocks G lab S E
  obtain ⟨H,hSize,hAdj,hLab,hEarly,hMaps⟩ :=
    graph_history_named G lab S E κ hκ (hLanguage.trans hθκ.le) stageType_card hLocal
  let ρ : (HistoryGraphLanguage C).Formula (Fin 2) := graphEdgeFormula
  have hDegree (r : R) (a : S r) :
      #(H.neighborSet (B.name r a)) = #((G r).neighborSet (E r a)) := by
    let x := B.name r a
    let d := #((G r).neighborSet (E r a))
    let A := H.neighborSet x
    let Old := {y : B.Names // H.Adj x y ∧ y.val.1 ≤ a.val.1}
    let Late := {y : B.Names // H.Adj x y ∧ a.val.1 < y.val.1}
    have hOld : #Old ≤ d := hEarly r a
    have hLateStage (y : Late) : ∃ j : Ordinal.{u},
        θ.ord ≤ j ∧ stageOrd y.val.val.1 = succ j ∧ j.card < d := by
      obtain ⟨t,c,b,hcx,hby,he⟩ := (hAdj x y.val).mp y.property.1
      have hlab := hLab t r c a hcx
      have hval : #((G t).neighborSet (E t c)) = d :=
        degreeTag_inj (hTag t (E t c)) (hTag r (E r a)) hlab
      have hleg : (G t).Adj (E t c) (E t b) :=
        (disjointAdj_iff G _ _).mp ((readGraphEdge G lab _ _).mp he)
      have hsx : (Q t).birth θ (E t c) = stageOrd a.val.1 := by
        rw [← hSlot t c]
        exact congrArg (fun z : B.Names => stageOrd z.val.1) hcx
      have hsy : (Q t).birth θ (E t b) = stageOrd y.val.val.1 := by
        rw [← hSlot t b]
        exact congrArg (fun z : B.Names => stageOrd z.val.1) hby
      have hlt : (Q t).birth θ (E t c) < (Q t).birth θ (E t b) := by
        rw [hsx,hsy]
        exact lt_of_not_ge (fun hh => (not_le_of_gt y.property.2) ((stageOrd_le_iff _ _).mp hh))
      obtain ⟨j,hθj,_,hjb,hjd⟩ := (Q t).late_neighbor_birth hκ hθκ hleg hlt
      exact ⟨j,hθj,hsy.symm.trans hjb,hval ▸ hjd⟩
    let lateCut (y : Late) : LateStage κ θ d := ⟨y.val.val.1,hLateStage y⟩
    have hLate (hd : ℵ₀ ≤ d) : #Late ≤ d := by
      apply cardinal_of_bounded_fibers hd lateCut lateStage_card_le
      intro i
      let f (y : {a : Late // lateCut a = i}) : B.NamesBornAt i.val :=
        ⟨y.val.val,congrArg (fun z : LateStage κ θ d => z.val) y.property⟩
      have hf : Injective f := fun _ _ he =>
        Subtype.ext (Subtype.ext (congrArg (fun z : B.NamesBornAt i.val => z.val) he))
      refine (Cardinal.mk_le_of_injective hf).trans ?_
      exact (B.namesBornAt_card i.val (aleph0_le_stageCard hθ i.val)
        (hLanguage.trans (Cardinal.ord_le.mp i.val.property)) (hPrefix i.val)).trans
        (lateStage_pow_le_of_gch hθ hGCH i)
    have hUpper : #A ≤ d := by
      have hs := cardinal_le_split (fun y : A => y.val.val.1 ≤ a.val.1)
      let eO : {y : A // y.val.val.1 ≤ a.val.1} ≃ Old := {
        toFun y := ⟨y.val.val,y.val.property,y.property⟩
        invFun y := ⟨⟨y.val,y.property.1⟩,y.property.2⟩
        left_inv := by intro y; rfl
        right_inv := by intro y; rfl
      }
      let eL : {y : A // ¬ y.val.val.1 ≤ a.val.1} ≃ Late := {
        toFun y := ⟨y.val.val,y.val.property,lt_of_not_ge y.property⟩
        invFun y := ⟨⟨y.val,y.property.1⟩,not_le_of_gt y.property.2⟩
        left_inv := by intro y; rfl
        right_inv := by intro y; rfl
      }
      rw [Cardinal.mk_congr eO,Cardinal.mk_congr eL] at hs
      by_cases hd : ℵ₀ ≤ d
      · exact hs.trans ((add_le_add hOld (hLate hd)).trans_eq (Cardinal.add_eq_left hd le_rfl))
      · letI : IsEmpty Late := ⟨fun y => (lateStage_isEmpty_of_finite (κ := κ) hθ
            (lt_of_not_ge hd)).false (lateCut y)⟩
        have h0 : #Late = 0 := by simp
        rw [h0,add_zero] at hs
        exact hs.trans hOld
    have hLower : d ≤ #A := by
      let f (y : (G r).neighborSet (E r a)) :
          H.neighborSet (B.name r a) := ⟨B.name r ((E r).symm y.val),by
        apply (SimpleGraph.edist_eq_one_iff_adj).mp
        have he := (hMaps r).2 (E r a) y.val
        simpa only [Equiv.symm_apply_apply,SimpleGraph.edist_eq_one_iff_adj.mpr y.property] using he⟩
      apply Cardinal.mk_le_of_injective (f := f)
      intro y z h
      apply Subtype.ext
      exact (hMaps r).1 (congrArg (fun w : H.neighborSet _ => w.val) h)
    exact le_antisymm hUpper hLower
  refine ⟨B.Names,H,hSize,?_ ,?_⟩
  · intro x
    obtain ⟨r,a,h⟩ := x.property
    have he : B.name r a = x := Subtype.ext h
    exact ⟨r,E r a,he ▸ hDegree r a⟩
  · intro r
    refine ⟨⟨_,(hMaps r).1⟩,(hMaps r).2,?_⟩
    intro x
    change #(H.neighborSet (B.name r ((E r).symm x))) = #((G r).neighborSet x)
    rw [hDegree,Equiv.apply_symm_apply]

end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.eventualGCH_valent_family


namespace InvariantsUniversality.ModelHistory
open Cardinal Ordinal Function Set
open scoped Cardinal Ordinal
open Order
universe u

structure HostGraphCode (W : Type u) where
  vertices : Set W
  graph : SimpleGraph vertices

def EventualGCHBelow (κ : Cardinal.{u}) : Prop :=
  ∃ β < κ, ∀ μ : Cardinal.{u}, β ≤ μ → ℵ₀ ≤ μ → μ < κ → 2 ^ μ = succ μ

theorem graphIso_edist {A B : Type u} {G : SimpleGraph A} {H : SimpleGraph B} (e : G ≃g H) (x y : A) :
    H.edist (e x) (e y) = G.edist x y := by
  apply edist_eq_of_walk_lengths G H e _ x y
  intro n p q
  constructor
  · intro hn
    have h := FiniteWalk.map e.symm (fun a b h => e.symm.map_rel_iff.mpr h) hn
    simpa only [RelIso.symm_apply_apply] using h
  · exact FiniteWalk.map e (fun a b h => e.map_rel_iff.mpr h)

theorem degree_bot {W : Type u} (x : W) : #((⊥ : SimpleGraph W).neighborSet x) = 0 := by
  haveI : IsEmpty ((⊥ : SimpleGraph W).neighborSet x) := ⟨fun w => w.property⟩
  exact Cardinal.mk_eq_zero _

/-- A single exact form of both eventual-GCH host assertions. Every
host degree belongs to the same allowed palette as the guest degrees. -/
theorem eventualGCH_valent_universal_palette {α : Ordinal.{u}}
    (hGap : α.card + ℵ₀ < ℵ_ α) (hEgch : EventualGCHBelow (ℵ_ α))
    (A : Cardinal.{u} → Prop) (hZero : A 0) :
    ∃ (Y : Type u) (H : SimpleGraph Y), #Y = ℵ_ α ∧
      (∀ y, A #(H.neighborSet y)) ∧
      ∀ (X : Type u) (G : SimpleGraph X), #X ≤ ℵ_ α →
        (∀ x, A #(G.neighborSet x)) → ∃ f : X ↪ Y, GraphValentIsometry G H f := by
  classical
  let κ := ℵ_ α
  obtain ⟨β,hβ,hTail⟩ := hEgch
  let θ := max β (max α.card ℵ₀)
  have hθ : ℵ₀ ≤ θ := (le_max_right _ _).trans (le_max_right _ _)
  have hα : α.card ≤ θ := (le_max_left _ _).trans (le_max_right _ _)
  have hθκ : θ < κ := max_lt_iff.mpr ⟨hβ,max_lt_iff.mpr
    ⟨(self_le_add_right _ _).trans_lt hGap,(self_le_add_left _ _).trans_lt hGap⟩⟩
  have hGCH (μ : Cardinal.{u}) (h₁ : θ ≤ μ) (h₂ : μ < κ) : 2 ^ μ = succ μ :=
    hTail μ ((le_max_left _ _).trans h₁) (hθ.trans h₁) h₂
  let W := κ.out
  let R := {r : HostGraphCode W // ∀ x, A #(r.graph.neighborSet x)}
  let V (r : R) : Type u := r.val.vertices
  let G (r : R) : SimpleGraph (V r) := r.val.graph
  have hV (r : R) : #(V r) ≤ κ := (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_out _)
  let r₀ : R := ⟨⟨univ,⊥⟩,fun x => (degree_bot x).symm ▸ hZero⟩
  have hCard₀ : #(V r₀) = κ := by
    change #↥(univ : Set W) = κ
    rw [Cardinal.mk_univ,Cardinal.mk_out]
  letI : Nonempty (Σ r : R, V r) := by
    have h₀ : Nonempty (V r₀) := Cardinal.mk_ne_zero_iff.mp
      (hCard₀.symm ▸ ne_of_gt (aleph0_pos.trans (hθ.trans_lt hθκ)))
    exact ⟨⟨r₀,h₀.some⟩⟩
  obtain ⟨Y,H,hSize,hOcc,hFam⟩ :=
    eventualGCH_valent_family hθ hα hθκ hGCH G hV
  obtain ⟨f₀,_⟩ := hFam r₀
  have hSizeLow : κ ≤ #Y := hCard₀ ▸ Cardinal.mk_le_of_injective f₀.injective
  refine ⟨Y,H,le_antisymm hSize hSizeLow,?_ ,?_⟩
  · intro y
    obtain ⟨r,x,he⟩ := hOcc y
    exact he.symm ▸ r.property x
  · intro X G₀ hX hA
    let b : X ↪ W := Classical.choice ((Cardinal.le_def _ _).mp ((Cardinal.mk_out _).symm ▸ hX))
    let e := Equiv.ofInjective b b.injective
    let F := G₀.comap e.symm
    let iso : G₀ ≃g F := (SimpleGraph.Iso.comap e.symm G₀).symm
    have hd (v : X) : #(G₀.neighborSet v) = #(F.neighborSet (e v)) :=
      Cardinal.mk_congr (iso.mapNeighborSet v)
    let r : R := ⟨⟨range b,F⟩,fun y => by
      have hh := hA (e.symm y)
      have he := hd (e.symm y)
      rw [e.apply_symm_apply] at he
      exact he ▸ hh⟩
    obtain ⟨f,hDist,hDeg⟩ := hFam r
    refine ⟨e.toEmbedding.trans f,?_ ,?_⟩
    · intro x y
      change H.edist (f (e x)) (f (e y)) = _
      exact (hDist (e x) (e y)).trans (graphIso_edist iso x y)
    · intro x
      change #(H.neighborSet (f (e x))) = _
      exact (hDeg (e x)).trans (hd x).symm

/-- The printed isometric eventual-GCH theorem (17.3.7), including the
strictly internal class whose vertex degrees all remain below λ. -/
theorem isometric_eventual_gch {α : Ordinal.{u}} (_hSing : (ℵ_ α).IsSingular)
    (hGap : α.card + ℵ₀ < ℵ_ α) (hGCH : EventualGCHBelow (ℵ_ α)) :
    (∃ (Y : Type u) (H : SimpleGraph Y), #Y = ℵ_ α ∧
      ∀ (X : Type u) (G : SimpleGraph X), #X ≤ ℵ_ α →
        ∃ f : X ↪ Y, GraphValentIsometry G H f) ∧
    (∃ (Y : Type u) (H : SimpleGraph Y), #Y = ℵ_ α ∧
      (∀ y, #(H.neighborSet y) < ℵ_ α) ∧
      ∀ (X : Type u) (G : SimpleGraph X), #X ≤ ℵ_ α →
        (∀ x, #(G.neighborSet x) < ℵ_ α) → ∃ f : X ↪ Y, GraphValentIsometry G H f) := by
  constructor
  · obtain ⟨Y,H,hY,_,hU⟩ := eventualGCH_valent_universal_palette hGap hGCH (fun _ => True) trivial
    exact ⟨Y,H,hY,fun X G hX => hU X G hX (fun _ => trivial)⟩
  · exact eventualGCH_valent_universal_palette hGap hGCH (fun d => d < ℵ_ α)
      (aleph0_pos.trans_le (Cardinal.aleph0_le_aleph _))

end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.isometric_eventual_gch
