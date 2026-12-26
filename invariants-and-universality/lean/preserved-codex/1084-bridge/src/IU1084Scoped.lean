import IURead
import IUEquivalence
import IUCanonical
import IUBitValues
import CohenModel

/-! §10.8.4. Conditional proof only. All unproved inputs are explicit. -/

/- Random1084Interfaces.lean -/
/-! Reverse inclusion over one random ground, §10.8.4.
Only the pure membership structure of CohenModel is used. -/

noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)

structure Ground (M : ZFSet.{0}) : Prop where
  count : Countable (↥M)
  transitive : M.IsTransitive
  model : ∃ U : IU16410.ZFCModel.{1}, ∃ e : U.obj ≃ ↥M,
    ∀ x y, U.mem x y ↔ (e x).val ∈ (e y).val

abbrev String₂ := List Bool

def stringCode (s : String₂) : ZFSet.{0} :=
  ZFSet.range fun i : Fin s.length =>
    pair (nat i.val) (nat (if s.get i then 1 else 0))

def rosterCode (D : Set String₂) : ZFSet.{0} :=
  ZFSet.range fun s : D => stringCode s.val

def endExtends (s t : String₂) : Prop := ∃ v, t = s ++ v

def denseOpen (D : Set String₂) : Prop :=
  (∀ s, ∃ t ∈ D, endExtends s t) ∧
  (∀ s ∈ D, ∀ t, endExtends s t → t ∈ D)

def headBits (z : Cantor) (n : ℕ) : String₂ :=
  List.ofFn fun i : Fin n => z i.val

def CohenOver (V : ZFSet.{0}) (z : Cantor) : Prop :=
  ∀ D : Set String₂, rosterCode D ∈ V → denseOpen D → ∃ n, headBits z n ∈ D

variable {V N : ZFSet.{0}}

def oldGroundPoset (S : RandomModel V) (hsub : V ⊆ N) (htrans : N.IsTransitive) :
    InternalForcing N where
  down := fun hy hx => htrans.subset_of_mem hy hx
  carrier := S.P.carrier
  orderCode := S.P.orderCode
  carrier_mem := hsub S.P.carrier_mem
  order_mem := hsub S.P.order_mem
  order_sub := S.P.order_sub
  refl := S.P.refl
  trans := S.P.trans

theorem ext_transitive (S : RandomModel V) (d : Cantor) : (S.ext d).IsTransitive :=
  fun _ hy _ hx => extension_transitive S.P (S.G d) hy hx

theorem old_order (S : RandomModel V) (hsub : V ⊆ N) (ht : N.IsTransitive)
    (p q : S.P.Conditions) :
    (oldGroundPoset S hsub ht).le p q ↔ S.P.le p q := Iff.rfl

theorem old_generic_restrict (S : RandomModel V) (hsub : V ⊆ N) (ht : N.IsTransitive)
    {G : Set S.P.Conditions} (h : Generic (oldGroundPoset S hsub ht) G) :
    Generic S.P G where
  nonempty := h.nonempty
  directed := h.directed
  upward := h.upward
  meets := fun hD => h.meets (hsub hD)

/-- Protected original-poset calculation. The parameter N in the old poset
is the actual extension by d. No recomputation of the forcing takes place. -/
def OldProduct : Prop :=
  ∀ {V : ZFSet.{0}}, Ground V → ∀ (S : RandomModel V) (d : Cantor) (hd : d ∈ R V),
    ∃ r : Cantor, r ∈ R V ∧
      Generic (oldGroundPoset S (S.ground_subset hd) (ext_transitive S d)) (S.G r) ∧
      CohenOver V (fun n => Bool.xor (d n) (r n))

def weave (d z : Cantor) (i : ℕ) : Bool :=
  if i % 2 = 0 then d (i / 2) else z (i / 2)

/-- Interface to the separate updated-iteration exceptional-open argument.
Only the null-cover consequence at the actual random parameter is needed. -/
def UpdatedNullSections : Prop :=
  ∀ {V : ZFSet.{0}}, Ground V → ∀ (S : RandomModel V) (d : Cantor), d ∈ R V →
    ∀ c : Code, c.raw ∈ V → fairHaar c.denote = 0 →
    ∃ a : Code, a.raw ∈ S.ext d ∧ fairHaar a.denote = 0 ∧
      ∀ z, weave d z ∈ c.denote → z ∈ a.denote

theorem weave_random (cover : UpdatedNullSections) (hV : Ground V) (S : RandomModel V)
    {d z : Cantor} (hd : d ∈ R V) (hz : z ∈ R (S.ext d)) :
    weave d z ∈ R V := by
  intro c hc hnull he
  obtain ⟨a, ha, h0, h⟩ := cover hV S d hd c hc hnull
  exact hz a ha h0 (h z he)

end IU1084
end

/- Ground1084.lean -/
/-! The membership equivalence is enough for the actual schemes with
parameters in the transitive set. Quantifiers here range over its members. -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}}

def belongs (x y : ↥M) : Prop := x.val ∈ y.val

theorem push_map {X Y : Type 1} (e : X → Y) (x : X) (s : ℕ → X) :
    e ∘ push x s = push (e x) (e ∘ s) := by
  funext n
  cases n <;> rfl

theorem realize_iso (U : ZFCModel.{1}) (e : U.obj ≃ ↥M)
    (he : ∀ a b, U.mem a b ↔ (e a).val ∈ (e b).val)
    (p : Formula) (s : ℕ → U.obj) :
    p.holds U.mem s ↔ p.holds belongs (e ∘ s) := by
  induction p generalizing s with
  | eq i j => simp [Formula.holds]
  | mem i j => exact he _ _
  | bot => exact Iff.rfl
  | imp p q ih jh => exact imp_congr (ih s) (jh s)
  | all p ih =>
    simp only [Formula.holds, ih, push_map]
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := e.surjective y
      exact h x
    · exact fun h x => h (e x)

namespace Ground
variable (h : Ground M)
include h

theorem sep (p : Formula) (s : ℕ → ↥M) (a : ↥M) :
    ∃ b : ↥M, ∀ x : ↥M, belongs x b ↔ belongs x a ∧ p.holds belongs (push x s) := by
  obtain ⟨U,e,he⟩ := h.model
  obtain ⟨b,hb⟩ := U.laws.separation p (e.symm ∘ s) (e.symm a)
  refine ⟨e b, ?_⟩
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  have H := hb x
  rw [realize_iso U e he, push_map, he, he, e.apply_symm_apply] at H
  rw [show e ∘ (e.symm ∘ s) = s by funext n; simp] at H
  exact H

theorem replace (p : Formula) (s : ℕ → ↥M) (a : ↥M)
    (hp : ∀ x : ↥M, belongs x a → ∃! y : ↥M, p.holds belongs (push y (push x s))) :
    ∃ b : ↥M, ∀ y : ↥M, belongs y b ↔
      ∃ x : ↥M, belongs x a ∧ p.holds belongs (push y (push x s)) := by
  obtain ⟨U,e,he⟩ := h.model
  have eq (x y : U.obj) :
      p.holds U.mem (push y (push x (e.symm ∘ s))) ↔
        p.holds belongs (push (e y) (push (e x) s)) := by
    rw [realize_iso U e he, push_map, push_map]
    rw [show e ∘ (e.symm ∘ s) = s by funext n; simp]
  have ha (x : U.obj) : U.mem x (e.symm a) ↔ belongs (e x) a := by
    rw [he, e.apply_symm_apply]
    rfl
  obtain ⟨b,hb⟩ := U.laws.replacement p (e.symm ∘ s) (e.symm a) (by
    intro x hx
    obtain ⟨y,hy,hu⟩ := hp (e x) ((ha x).mp hx)
    obtain ⟨y,rfl⟩ := e.surjective y
    exact ⟨y, (eq _ _).mpr hy, fun z hz => e.injective (hu _ ((eq _ _).mp hz))⟩)
  refine ⟨e b, ?_⟩
  intro y
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [e.surjective.exists]
  have H := hb y
  simp only [he y b, ha, eq] at H
  exact H

theorem empty : (∅ : ZFSet) ∈ M := by
  obtain ⟨U,e,he⟩ := h.model
  have eq : (e U.empty).val = ∅ := by
    apply (ZFSet.eq_empty _).mpr
    intro x hx
    obtain ⟨y, hy⟩ := e.surjective ⟨x,h.transitive.mem_trans hx (e U.empty).property⟩
    exact U.laws.empty_spec y ((he _ _).mpr (by rw [hy]; exact hx))
  exact eq ▸ (e U.empty).property

theorem upair {a b : ZFSet.{0}} (ha : a ∈ M) (hb : b ∈ M) : ({a,b} : ZFSet) ∈ M := by
  obtain ⟨U,e,he⟩ := h.model
  obtain ⟨x,hx⟩ := e.surjective ⟨a,ha⟩
  obtain ⟨y,hy⟩ := e.surjective ⟨b,hb⟩
  have eq : (e (U.pair x y)).val = ({a,b} : ZFSet) := by
    apply ZFSet.ext
    intro z
    rw [mem_insert_iff,mem_singleton]
    by_cases hz : z ∈ M
    · obtain ⟨u,hu⟩ := e.surjective ⟨z,hz⟩
      have H := U.laws.pair_spec x y u
      rw [he, ← e.apply_eq_iff_eq, ← e.apply_eq_iff_eq (x := u) (y := y), hu,hx,hy] at H
      simpa using H
    · exact iff_of_false (fun h' => hz (h.transitive.mem_trans h' (e _).property))
        (by rintro (rfl|rfl) <;> contradiction)
  exact eq ▸ (e _).property

theorem union {a : ZFSet.{0}} (ha : a ∈ M) : sUnion a ∈ M := by
  obtain ⟨U,e,he⟩ := h.model
  obtain ⟨x,hx⟩ := e.surjective ⟨a,ha⟩
  have eq : (e (U.sUnion x)).val = sUnion a := by
    apply ZFSet.ext
    intro z
    rw [mem_sUnion]
    constructor
    · intro hz
      obtain ⟨u,hu⟩ := e.surjective ⟨z,h.transitive.mem_trans hz (e _).property⟩
      obtain ⟨v,hv,hv'⟩ := (U.laws.union_spec x u).mp ((he _ _).mpr (by rw [hu]; exact hz))
      exact ⟨(e v).val, by simpa only [hx] using (he _ _).mp hv,
        by simpa only [hu] using (he _ _).mp hv'⟩
    · rintro ⟨b,hb,hz⟩
      have hm := h.transitive.mem_trans hb ha
      obtain ⟨v,hv⟩ := e.surjective ⟨b,hm⟩
      obtain ⟨u,hu⟩ := e.surjective ⟨z,h.transitive.mem_trans hz hm⟩
      have H := (he u _).mp ((U.laws.union_spec x u).mpr
        ⟨v,(he _ _).mpr (by rw [hv,hx]; exact hb),(he _ _).mpr (by rw [hu,hv]; exact hz)⟩)
      simpa only [hu] using H
  exact eq ▸ (e _).property

theorem power {a : ZFSet.{0}} (ha : a ∈ M) :
    ∃ b ∈ M, ∀ x ∈ M, x ∈ b ↔ x ⊆ a := by
  obtain ⟨U,e,he⟩ := h.model
  obtain ⟨u,hu⟩ := e.surjective ⟨a,ha⟩
  refine ⟨_,(e (U.power u)).property,fun x hx => ?_⟩
  obtain ⟨v,hv⟩ := e.surjective ⟨x,hx⟩
  have H := U.laws.power_spec u v
  simp only [IU16410.Sets.sub, he, hv, hu] at H
  refine H.trans ⟨fun h' z hz => ?_, fun h' z hz => h' hz⟩
  obtain ⟨w,hw⟩ := e.surjective ⟨z,h.transitive.mem_trans hz hx⟩
  simpa only [hw] using h' w (by rw [hw]; exact hz)

end Ground

theorem extension_count (S : RandomModel M) (G : Set S.P.Conditions) :
    Countable (↥(extension S.P G)) := by
  let _ := S.count
  let f : ↥M → ZFSet.{0} := fun t => val S.P G t.val
  have h : {x | x ∈ extension S.P G} ⊆ Set.range f := by
    intro x hx
    obtain ⟨t,ht,_,rfl⟩ := (mem_extension S.P G x).mp hx
    exact ⟨⟨t,ht⟩,rfl⟩
  exact ((Set.countable_range f).mono h).to_subtype

end IU1084
end

/- Definable1084.lean -/
/-! Definability for actual ZF sets, using only membership, equality, implication,
false and universal quantification. The indices in an assignment are free variables. -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}}
abbrev Env (M : ZFSet.{0}) := ℕ → ↥M

def D (P : Env M → Prop) : Prop :=
  ∃ p : Formula, ∀ s : Env M, p.holds belongs s ↔ P s

def tail (s : Env M) : Env M := fun i => s (i+1)

namespace D
variable {P Q : Env M → Prop}

theorem congr (hp : D P) (he : ∀ s, P s ↔ Q s) : D Q := by
  obtain ⟨p,h⟩ := hp
  exact ⟨p,fun s => (h s).trans (he s)⟩

theorem eq (i j : ℕ) : D (fun s : Env M => (s i).val = (s j).val) :=
  ⟨.eq i j,fun _ => Subtype.ext_iff⟩

theorem mem (i j : ℕ) : D (fun s : Env M => (s i).val ∈ (s j).val) :=
  ⟨.mem i j, fun _ => Iff.rfl⟩

theorem imp (h : D P) (k : D Q) : D (fun s => P s → Q s) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨.imp p q,fun s => imp_congr (h s) (k s)⟩

theorem neg (h : D P) : D (fun s => ¬P s) := h.imp ⟨.bot,fun _ => Iff.rfl⟩

theorem conj (h : D P) (k : D Q) : D (fun s => P s ∧ Q s) :=
  (h.imp k.neg).neg.congr fun _ => by simp

theorem disj (h : D P) (k : D Q) : D (fun s => P s ∨ Q s) :=
  (h.neg.imp k).congr fun _ => by tauto

theorem iff (h : D P) (k : D Q) : D (fun s => P s ↔ Q s) :=
  ((h.imp k).conj (k.imp h)).congr fun _ => iff_iff_implies_and_implies.symm

theorem all {F : Env M → ZFSet.{0} → Prop}
    (h : D (fun s : Env M => F (tail s) (s 0).val)) : D (fun s => ∀ x ∈ M, F s x) := by
  obtain ⟨p,h⟩ := h
  refine ⟨.all p,fun s => ?_⟩
  exact ⟨fun H x hx => (h (push ⟨x,hx⟩ s)).mp (H _),fun H x =>
    (h (push x s)).mpr (H x x.property)⟩

theorem ex {F : Env M → ZFSet.{0} → Prop}
    (h : D (fun s : Env M => F (tail s) (s 0).val)) : D (fun s => ∃ x ∈ M, F s x) :=
  (all (F := fun s x => ¬ F s x) h.neg).neg.congr fun _ => by simp

theorem upair (h : Ground M) (i j k : ℕ) :
    D (fun s : Env M => (s i).val = ({(s j).val,(s k).val} : ZFSet)) := by
  apply congr (P := fun s => ∀ x ∈ M, x ∈ (s i).val ↔ x = (s j).val ∨ x = (s k).val)
  · exact all (F := fun s x => x ∈ (s i).val ↔ x = (s j).val ∨ x = (s k).val)
      ((mem 0 (i+1)).iff ((eq 0 (j+1)).disj (eq 0 (k+1))))
  · intro s
    constructor
    · intro H
      refine ZFSet.ext fun x => ?_
      rw [mem_pair]
      exact ⟨fun hx => (H _ (h.transitive.mem_trans hx (s i).property)).mp hx,
        fun hx => (H _ (by rcases hx with rfl|rfl <;> exact Subtype.property _)).mpr hx⟩
    · intro H x _
      rw [H,mem_pair]

theorem prod (h : Ground M) (i j k : ℕ) :
    D (fun s : Env M => (s i).val = pair (s j).val (s k).val) := by
  apply congr (P := fun s => ∃ a ∈ M, ∃ b ∈ M,
    a = ({(s j).val,(s j).val} : ZFSet) ∧ b = ({(s j).val,(s k).val} : ZFSet) ∧
    (s i).val = ({a,b} : ZFSet))
  · apply D.ex
    apply D.ex
    exact (upair h 1 (j+2) (j+2)).conj
      ((upair h 0 (j+2) (k+2)).conj (upair h (i+2) 1 0))
  · intro s
    constructor
    · rintro ⟨a,_,b,_,rfl,rfl,he⟩
      rw [pair_eq_singleton] at he
      exact he
    · intro he
      refine ⟨_,h.upair (s j).property (s j).property,
        _,h.upair (s j).property (s k).property,rfl,rfl,?_⟩
      rw [pair_eq_singleton]
      exact he
end D

structure TermD (M : ZFSet.{0}) (f : Env M → ZFSet.{0}) : Prop where
  inside : ∀ s, f s ∈ M
  desc : ∀ (r : ℕ → ℕ) (j : ℕ), D (fun s : Env M => (s j).val = f (s ∘ r))

namespace TermD
variable {f g : Env M → ZFSet.{0}}

theorem var (i : ℕ) : TermD M (fun s => (s i).val) :=
  ⟨fun s => (s i).property,fun r j => D.eq j (r i)⟩

theorem lift (hf : TermD M f) : TermD M (fun s => f (tail s)) :=
  ⟨fun _ => hf.inside _,fun r j => hf.desc (fun i => r (i+1)) j⟩

theorem pairD (h : Ground M) (hf : TermD M f) (hg : TermD M g) :
    TermD M (fun s => pair (f s) (g s)) where
  inside s := h.upair (by simpa using h.upair (hf.inside s) (hf.inside s))
    (h.upair (hf.inside s) (hg.inside s))
  desc r j := by
    apply D.congr (P := fun s : Env M => ∃ a ∈ M, ∃ b ∈ M,
      a = f (s ∘ r) ∧ b = g (s ∘ r) ∧ (s j).val = pair a b)
    · apply D.ex
      apply D.ex
      exact (hf.desc (fun i => r i + 2) 1).conj
        ((hg.desc (fun i => r i + 2) 0).conj (D.prod h (j+2) 1 0))
    · intro s
      exact ⟨by rintro ⟨a,_,b,_,rfl,rfl,H⟩; exact H,fun H =>
        ⟨_,hf.inside _,_,hg.inside _,rfl,rfl,H⟩⟩

theorem rel (hf : TermD M f) (hg : TermD M g) (R : ZFSet.{0} → ZFSet.{0} → Prop)
    (hr : D (fun s : Env M => R (s 1).val (s 0).val)) : D (fun s => R (f s) (g s)) := by
  apply D.congr (P := fun s : Env M => ∃ a ∈ M, ∃ b ∈ M, a = f s ∧ b = g s ∧ R a b)
  · apply D.ex
    apply D.ex
    exact (hf.desc (· + 2) 1).conj ((hg.desc (· + 2) 0).conj hr)
  · intro s
    exact ⟨by rintro ⟨a,_,b,_,rfl,rfl,H⟩; exact H,fun H =>
        ⟨_,hf.inside _,_,hg.inside _,rfl,rfl,H⟩⟩

theorem eq (hf : TermD M f) (hg : TermD M g) : D (fun s => f s = g s) :=
  hf.rel hg Eq (D.eq 1 0)

theorem mem (hf : TermD M f) (hg : TermD M g) : D (fun s => f s ∈ g s) :=
  hf.rel hg (· ∈ ·) (D.mem 1 0)

theorem ball (h : Ground M) (hf : TermD M f) {F : Env M → ZFSet.{0} → Prop}
    (hp : D (fun s => F (tail s) (s 0).val)) : D (fun s => ∀ x ∈ f s, F s x) := by
  apply D.congr (P := fun s => ∀ x ∈ M, x ∈ f s → F s x)
  · apply D.all
    exact ((var 0).mem hf.lift).imp hp
  · exact fun s => ⟨fun H x hx => H x (h.transitive.mem_trans hx (hf.inside s)) hx,
      fun H x _ hx => H x hx⟩

theorem bex (h : Ground M) (hf : TermD M f) {F : Env M → ZFSet.{0} → Prop}
    (hp : D (fun s => F (tail s) (s 0).val)) : D (fun s => ∃ x ∈ f s, F s x) := by
  apply D.congr (P := fun s => ∃ x ∈ M, x ∈ f s ∧ F s x)
  · apply D.ex
    exact ((var 0).mem hf.lift).conj hp
  · exact fun s => ⟨by rintro ⟨x,_,hx,H⟩; exact ⟨x,hx,H⟩,
      by rintro ⟨x,hx,H⟩; exact ⟨x,h.transitive.mem_trans hx (hf.inside s),hx,H⟩⟩

end TermD
end IU1084

namespace IU1084
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}}

theorem Ground.separate (h : Ground M) {a : ZFSet.{0}} (ha : a ∈ M)
    {P : ZFSet.{0} → Prop} {Q : Env M → Prop} (s : Env M)
    (hd : D Q) (he : ∀ x : ↥M, Q (push x s) ↔ P x.val) :
    DecisionFormula.Separate M a P := by
  obtain ⟨p,hp⟩ := hd
  obtain ⟨b,hb⟩ := h.sep p s ⟨a,ha⟩
  exact ⟨_,b.property,fun x hx => (hb ⟨x,hx⟩).trans
    (and_congr_right fun _ => (hp _).trans (he _))⟩

theorem Ground.replacement (h : Ground M)
    {P : ZFSet.{0} → ZFSet.{0} → Prop} {Q : Env M → Prop} (s : Env M)
    (hd : D Q) (he : ∀ x y : ↥M, Q (push y (push x s)) ↔ P x.val y.val) :
    CheckFormula.Replace M P := by
  intro a ha H
  obtain ⟨p,hp⟩ := hd
  obtain ⟨b,hb⟩ := h.replace p s ⟨a,ha⟩ (by
    intro x hx
    obtain ⟨y,hy,he',hu⟩ := H x.val hx
    refine ⟨⟨y,hy⟩,(hp _).mpr ((he x _).mpr he'),fun z hz => Subtype.ext ?_⟩
    exact hu z.val z.property ((he _ _).mp ((hp _).mp hz)))
  refine ⟨_,b.property,fun y hy => (hb ⟨y,hy⟩).trans ?_⟩
  constructor
  · rintro ⟨x,hx,Hx⟩
    exact ⟨x.val,hx,(he x ⟨y,hy⟩).mp ((hp _).mp Hx)⟩
  · rintro ⟨x,hx,Hx⟩
    exact ⟨⟨x,h.transitive.mem_trans hx ha⟩,hx,(hp _).mpr ((he _ _).mpr Hx)⟩

macro "first_order" h:term : tactic =>
  `(tactic| (repeat' first
    | apply D.all
    | apply D.ex
    | apply TermD.ball $h
    | apply TermD.bex $h
    | apply D.iff
    | apply D.conj
    | apply D.disj
    | apply D.neg
    | apply D.imp
    | apply TermD.eq
    | apply TermD.mem
    | apply TermD.pairD $h
    | apply TermD.var
    | assumption))

end IU1084
end

/- GroundFragment1084.lean -/
noncomputable section
namespace IU1084.Ground
open IUActualGroundForcing IU1082 ZFSet IU16410
open CheckFormula DecisionFormula
variable {M : ZFSet.{0}} (h : Ground M)
include h

def auxForcing : InternalForcing M where
  down := fun hy hx => h.transitive.mem_trans hx hy
  carrier := ∅
  orderCode := ∅
  carrier_mem := h.empty
  order_mem := h.empty
  order_sub := fun _ hx => (ZFSet.notMem_empty _ hx).elim
  refl := fun p => (ZFSet.notMem_empty _ p.property).elim
  trans := fun hp => (ZFSet.notMem_empty _ hp).elim

theorem baseFragment : BaseFragment M where
  pairing := by
    intro x hx y hy
    exact ⟨_,h.upair hx hy,(BaseFormula.unordered_iff h.auxForcing (h.upair hx hy)).mpr rfl⟩
  unions := by
    intro x hx
    refine ⟨_,h.union hx,fun w _ => mem_sUnion.trans ?_⟩
    exact ⟨by rintro ⟨t,ht,hw⟩; exact ⟨t,h.transitive.mem_trans ht hx,ht,hw⟩,
      by rintro ⟨t,_,ht,hw⟩; exact ⟨t,ht,hw⟩⟩
  power := by
    intro x hx
    obtain ⟨y,hy,H⟩ := h.power hx
    exact ⟨y,hy,fun w hw => (H w hw).trans ⟨fun hw' _ _ ht => hw' ht,
      fun H' _ ht => H' _ (h.transitive.mem_trans ht hw) ht⟩⟩
  productSep := by
    intro x hx y hy s hs
    suffices Separate M s (fun z => z ∈ prod x y) by
      obtain ⟨t,ht,H⟩ := this
      exact ⟨t,ht,fun w hw => by rw [H w hw,BaseFormula.inProduct_iff h.auxForcing hx hy hw]⟩
    apply h.separate hs (Q := fun s => ∃ a ∈ (s 1).val, ∃ b ∈ (s 2).val,
      (s 0).val = pair a b) (push ⟨x,hx⟩ (fun _ => ⟨y,hy⟩))
    · first_order h
    · exact fun _ => mem_prod.symm

theorem chk : CheckFragment M where
  toGroundBase := groundBase h.auxForcing h.baseFragment
  graphs := by
    intro C hC
    apply h.replacement (Q := fun s => LeastGraph M (s 2).val (s 1).val (s 0).val)
      (fun _ => ⟨C,hC⟩)
    · unfold LeastGraph Covers Valid
      first_order h
    · exact fun _ _ => Iff.rfl
  values := by
    intro F hF
    apply h.replacement (Q := fun s => pair (s 1).val (s 0).val ∈ (s 2).val)
      (fun _ => ⟨F,hF⟩)
    · first_order h
    · exact fun _ _ => Iff.rfl
  flipped := by
    intro F hF
    apply h.replacement (Q := fun s => Flip M (s 2).val (s 1).val (s 0).val)
      (fun _ => ⟨F,hF⟩)
    · unfold Flip
      first_order h
    · exact fun _ _ => Iff.rfl
  domain := by
    apply h.replacement (Q := fun s => ∃ v ∈ M, (s 1).val = pair (s 0).val v)
      (fun _ => ⟨∅,h.empty⟩)
    · first_order h
    · exact fun _ _ => Iff.rfl

end IU1084.Ground

namespace IU1084.Ground
open IUActualGroundForcing IU1082 ZFSet IU16410
open CheckFormula DecisionFormula
variable {M : ZFSet.{0}} (h : Ground M)
include h

set_option maxHeartbeats 3000000

theorem table : TableFragment M where
  toCheckFragment := h.chk
  certificates := by
    intro C hC O hO A hA D hD
    apply h.separate hD (Q := fun s => EqFormula.Certified M (s 1).val (s 2).val
      (s 3).val (s 0).val) (push ⟨C,hC⟩ (push ⟨O,hO⟩ (fun _ => ⟨A,hA⟩)))
    · unfold EqFormula.Certified EqFormula.Forced EqFormula.Post EqFormula.Side
      first_order h
    · exact fun _ => Iff.rfl
  sepWitness := by
    intro C hC O hO a ha b hb
    apply h.separate hC (Q := fun s => DecideWitness M (s 1).val (s 2).val
      (s 0).val (s 3).val (s 4).val)
      (push ⟨C,hC⟩ (push ⟨O,hO⟩ (push ⟨a,ha⟩ (fun _ => ⟨b,hb⟩))))
    · unfold DecideWitness Witness EqFormula.Forced EqFormula.Post EqFormula.Side
      first_order h
    · exact fun _ => Iff.rfl
  sepEq := by
    intro C hC O hO a ha b hb
    apply h.separate hC (Q := fun s => DecideEq M (s 1).val (s 2).val
      (s 0).val (s 3).val (s 4).val)
      (push ⟨C,hC⟩ (push ⟨O,hO⟩ (push ⟨a,ha⟩ (fun _ => ⟨b,hb⟩))))
    · unfold DecideEq Failure Witness EqFormula.Forced EqFormula.Post EqFormula.Side
      first_order h
    · exact fun _ => Iff.rfl
  sepTable := by
    intro S hS C hC O hO F hF b hb
    apply h.separate hS (Q := fun s => TableFormula M (s 1).val (s 2).val
      (s 3).val (s 4).val (s 0).val)
      (push ⟨C,hC⟩ (push ⟨O,hO⟩ (push ⟨F,hF⟩ (fun _ => ⟨b,hb⟩))))
    · unfold TableFormula Member Witness EqFormula.Forced EqFormula.Post EqFormula.Side
      first_order h
    · exact fun _ => Iff.rfl

theorem models : ModelsGround M := by
  intro c
  apply (IUActualGroundForcing.Membership.realize_iff h.auxForcing h.baseFragment c.code c.closed).mpr
  cases c with
  | pairing => exact h.baseFragment.pairing
  | unions => exact h.baseFragment.unions
  | power => exact h.baseFragment.power
  | productSep => exact h.baseFragment.productSep
  | graphs => exact h.chk.graphs
  | values => exact h.chk.values
  | flipped => exact h.chk.flipped
  | domain => exact h.chk.domain
  | certificates => exact h.table.certificates
  | sepWitness => exact h.table.sepWitness
  | sepEq => exact h.table.sepEq
  | sepTable => exact h.table.sepTable

theorem truth (P : InternalForcing M) : Truth P := truth_of_models P h.models

end IU1084.Ground
end

/- Naturals1084.lean -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}}

def NextSet (M a b : ZFSet.{0}) : Prop :=
  ∀ x ∈ M, x ∈ b ↔ x = a ∨ x ∈ a

theorem next_iff (h : Ground M) {a b : ZFSet.{0}} (ha : a ∈ M) (hb : b ∈ M) :
    NextSet M a b ↔ b = insert a a := by
  constructor
  · intro H
    apply ZFSet.ext
    intro x
    rw [mem_insert_iff]
    exact ⟨fun hx => (H _ (h.transitive.mem_trans hx hb)).mp hx,fun hx =>
      (H _ (by rcases hx with rfl|hx; exact ha; exact h.transitive.mem_trans hx ha)).mpr hx⟩
  · rintro rfl x _
    exact mem_insert_iff

theorem nat_succ (n : ℕ) : nat (n+1) = insert (nat n) (nat n) := by
  rw [nat,Nat.cast_succ,Ordinal.toZFSet_add_one]
  rfl

theorem nat_zero : nat 0 = ∅ := by simp [nat]

theorem Ground.infinity (h : Ground M) : ZFSet.omega ∈ M := by
  obtain ⟨U,e,he⟩ := h.model
  have h0 : (e U.empty).val = ∅ := by
    apply (ZFSet.eq_empty _).mpr
    intro x hx
    obtain ⟨y, hy⟩ := e.surjective ⟨x,h.transitive.mem_trans hx (e U.empty).property⟩
    exact U.laws.empty_spec y ((he _ _).mpr (by rw [hy]; exact hx))
  have hs (x : U.obj) : (e (U.succ x)).val = insert (e x).val (e x).val := by
    apply (next_iff h (e x).property (e _).property).mp
    intro t ht
    obtain ⟨w,hw⟩ := e.surjective ⟨t,ht⟩
    have H : U.mem w (U.succ x) ↔ w = x ∨ U.mem w x := by
      simp only [Sets.succ,Sets.singleton,U.laws.union_spec,U.laws.pair_spec]
      constructor
      · rintro ⟨u,rfl|rfl,hu⟩
        · exact Or.inr hu
        · exact Or.inl (((U.laws.pair_spec _ _ _).mp hu).elim id id)
      · rintro (rfl|hm)
        · exact ⟨_,Or.inr rfl,(U.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
        · exact ⟨_,Or.inl rfl,hm⟩
    rw [he, he, ← e.apply_eq_iff_eq,hw,Subtype.ext_iff] at H
    exact H
  let I := (e U.omega).val
  have hI : I ∈ M := (e U.omega).property
  have hz : ∅ ∈ I := h0 ▸ (he _ _).mp U.laws.infinity.1.1
  have hi {x : ZFSet.{0}} (hx : x ∈ I) : insert x x ∈ I := by
    obtain ⟨u,hu⟩ := e.surjective ⟨x,h.transitive.mem_trans hx hI⟩
    have H := (he _ _).mp (U.laws.infinity.1.2 u ((he _ _).mpr (by rw [hu]; exact hx)))
    rw [hs,hu] at H
    exact H
  obtain ⟨J,hJ,hj⟩ := h.separate hI
    (P := fun x => x = ∅ ∨ ∃ y ∈ I, NextSet M y x)
    (Q := fun s => (s 0).val = (s 1).val ∨ ∃ y ∈ (s 2).val, NextSet M y (s 0).val)
    (push ⟨∅,h.empty⟩ (fun _ => ⟨I,hI⟩)) (by unfold NextSet; first_order h)
    (fun _ => Iff.rfl)
  have sub : I ⊆ J := by
    obtain ⟨j,ej⟩ := e.surjective ⟨J,hJ⟩
    have ind : U.inductiveSet j := by
      constructor
      · rw [he,ej,h0]
        exact (hj ∅ h.empty).mpr ⟨hz,.inl rfl⟩
      · intro u hu
        rw [he,ej] at hu
        have h' := ((hj _ (e u).property).mp hu).1
        rw [he,ej]
        exact (hj _ (e _).property).mpr ⟨by rw [hs]; exact hi h',
          .inr ⟨_,h',(next_iff h (e u).property (e _).property).mpr (hs _)⟩⟩
    intro x hx
    obtain ⟨u,hu⟩ := e.surjective ⟨x,h.transitive.mem_trans hx hI⟩
    have H := (he _ _).mp (U.laws.infinity.2 j ind u ((he _ _).mpr (by rw [hu]; exact hx)))
    rw [hu,ej] at H
    exact H
  have eq : I = ZFSet.omega := by
    apply ZFSet.ext
    intro x
    constructor
    · induction x using ZFSet.inductionOn with
      | _ x ih =>
        intro hx
        have hm := h.transitive.mem_trans hx hI
        rcases ((hj _ hm).mp (sub hx)).2 with rfl|⟨y,hy,H⟩
        · exact omega_zero
        · have hxy := (next_iff h (h.transitive.mem_trans hy hI) hm).mp H
          rw [hxy]
          exact omega_succ (ih y (by rw [hxy]; exact mem_insert _ _) hy)
    · rw [omega_eq_nat_range,mem_range]
      rintro ⟨n,rfl⟩
      induction n with
      | zero => rwa [nat_zero]
      | succ n ih => rw [nat_succ]; exact hi ih
  exact eq ▸ hI

theorem Ground.num (h : Ground M) (n : ℕ) : nat n ∈ M :=
  h.transitive.mem_trans (nat_omega n) h.infinity

end IU1084
end

/- Value1084.lean -/
/-! Closure under evaluation of actual names. No genericity is needed for
this calculation. The only filter parameter is its set of conditions. -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M V : ZFSet.{0}}

theorem Ground.insertMem (h : Ground M) {a b : ZFSet.{0}} (ha : a ∈ M) (hb : b ∈ M) :
    insert a b ∈ M := by
  rw [insert_eq]
  exact h.chk.toGroundBase.union (h.chk.toGroundBase.singleton ha) hb

theorem Ground.cut (h : Ground M) {a : ZFSet.{0}} (ha : a ∈ M)
    {P : ZFSet.{0} → Prop} {Q : Env M → Prop} (s : Env M)
    (hd : D Q) (he : ∀ x : ↥M, Q (push x s) ↔ P x.val) : a.sep P ∈ M := by
  obtain ⟨b,hb,H⟩ := h.separate ha s hd he
  suffices b = a.sep P by rwa [← this]
  refine ZFSet.ext fun x => ?_
  rw [mem_sep]
  exact ⟨fun hx => (H _ (h.transitive.mem_trans hx hb)).mp hx,
    fun hx => (H _ (h.transitive.mem_trans hx.1 ha)).mpr hx⟩

theorem right_mem {a b c : ZFSet.{0}} (h : pair a b ∈ c) :
    b ∈ sUnion (sUnion c) :=
  mem_sUnion.mpr ⟨{a,b},mem_sUnion.mpr ⟨_,h,mem_pair.mpr (.inr rfl)⟩,mem_pair.mpr (.inr rfl)⟩

namespace Value
def Child (H a b : ZFSet.{0}) := ∃ p ∈ H, pair b p ∈ a

def Valid (M H F : ZFSet.{0}) :=
  ∀ e ∈ F, ∃ t ∈ M, ∃ v ∈ M, e = pair t v ∧
    (∀ b ∈ M, Child H t b → ∃ w ∈ M, pair b w ∈ F) ∧
    ∀ w ∈ M, w ∈ v ↔ ∃ b ∈ M, Child H t b ∧ pair b w ∈ F

def Covers (M H t F : ZFSet.{0}) :=
  Valid M H F ∧ ∃ v ∈ M, pair t v ∈ F

def Least (M H t F : ZFSet.{0}) :=
  Covers M H t F ∧ ∀ J ∈ M, Covers M H t J → ∀ e ∈ F, e ∈ J

variable (P : InternalForcing V) (G : Set P.Conditions)
local notation "H₀" => filterSet P G
local notation "v₀" => val P G

theorem child_iff (a b : ZFSet.{0}) : Child H₀ a b ↔
    ∃ p : P.Conditions, pair b p.val ∈ a ∧ p ∈ G := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨q,rfl⟩ := mem_range.mp hp
    exact ⟨_,h,q.property⟩
  · rintro ⟨p,h,hp⟩
    exact ⟨_,(mem_filterSet P G p).mpr hp,h⟩

theorem val_iff (a z : ZFSet.{0}) : z ∈ v₀ a ↔ ∃ b, Child H₀ a b ∧ z = v₀ b := by
  rw [mem_val]
  simp only [child_iff]
  exact ⟨by rintro ⟨b,p,hb,hp,hw⟩; exact ⟨b,⟨p,hb,hp⟩,hw⟩,
    by rintro ⟨b,⟨p,hb,hp⟩,hw⟩; exact ⟨b,p,hb,hp,hw⟩⟩

variable {a b F v : ZFSet.{0}} (h : Ground M)
include h

theorem down {H : ZFSet.{0}} (ha : a ∈ M) (hc : Child H a b) : b ∈ M := by
  obtain ⟨_,_,he⟩ := hc
  exact h.transitive.mem_trans (child_bound he) (h.union (h.union ha))

theorem sound {a v : ZFSet.{0}} (hf : Valid M H₀ F) (he : pair a v ∈ F) :
    a ∈ M ∧ v ∈ M ∧ v = v₀ a ∧ ∀ z, Child H₀ a z → pair z (v₀ z) ∈ F := by
  obtain ⟨x,hx,y,hy,e,hd,hs⟩ := hf _ he
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  have K (z) (hz : Child H₀ a z) (w) (hw : pair z w ∈ F) : w ∈ M ∧ w = v₀ z := by
    have lt : z.rank < a.rank := by obtain ⟨_,_,hp⟩ := hz; exact child_rank hp
    have hh := sound hf hw
    exact ⟨hh.2.1,hh.2.2.1⟩
  have dom (z) (hz : Child H₀ a z) : v₀ z ∈ M ∧ pair z (v₀ z) ∈ F := by
    obtain ⟨w,hw,hw'⟩ := hd z (down h hx hz) hz
    rw [← (K z hz w hw').2]
    exact ⟨hw,hw'⟩
  refine ⟨hx,hy,?_,fun z hz => (dom z hz).2⟩
  apply ZFSet.ext
  intro z
  rw [val_iff]
  constructor
  · intro hz
    obtain ⟨t,_,ht,hw⟩ := (hs _ (h.transitive.mem_trans hz hy)).mp hz
    exact ⟨t,ht,(K t ht z hw).2⟩
  · rintro ⟨t,ht,rfl⟩
    exact (hs _ (dom t ht).1).mpr ⟨_,down h hx ht,ht,(dom t ht).2⟩
termination_by a.rank
decreasing_by exact lt

def Correct (M F : ZFSet.{0}) :=
  ∀ e ∈ F, ∃ t ∈ M, v₀ t ∈ M ∧ e = pair t (v₀ t) ∧
    ∀ z, Child H₀ t z → pair z (v₀ z) ∈ F

theorem correct (hf : Valid M H₀ F) : Correct P G M F := by
  intro e he
  obtain ⟨t,_,u,_,rfl,_⟩ := hf e he
  obtain ⟨ht,hu,rfl,hh⟩ := sound P G h hf he
  exact ⟨_,ht,hu,rfl,hh⟩

omit h in
theorem entry (hf : Correct P G M F) (he : pair a v ∈ F) : v ∈ M ∧ v = v₀ a := by
  obtain ⟨t,_,hu,e,_⟩ := hf _ he
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨hu,rfl⟩

theorem valid (hf : Correct P G M F) : Valid M H₀ F := by
  intro e he
  obtain ⟨t,ht,hv,rfl,hd⟩ := hf e he
  refine ⟨_,ht,_,hv,rfl,fun b _ hb => ⟨_,(entry P G hf (hd b hb)).1,hd b hb⟩,?_⟩
  intro z _
  rw [val_iff]
  exact ⟨by rintro ⟨b,hb,rfl⟩; exact ⟨_,down h ht hb,hb,hd b hb⟩,
    by rintro ⟨b,_,hb,he⟩; exact ⟨_,hb,(entry P G hf he).2⟩⟩

set_option maxHeartbeats 1500000

theorem graph_replace (hg : H₀ ∈ M) : CheckFormula.Replace M (Least M H₀) := by
  apply h.replacement (Q := fun s => Least M (s 2).val (s 1).val (s 0).val)
    (fun _ => ⟨_,hg⟩)
  · unfold Least Covers Valid Child
    first_order h
  · exact fun _ _ => Iff.rfl

theorem least {a : ZFSet.{0}} (hg : H₀ ∈ M) (ha : a ∈ M) : ∃ F ∈ M, Least M H₀ a F := by
  let A := (sUnion (sUnion a)).sep (Child H₀ a)
  have hA : A ∈ M := by
    apply h.cut (h.union (h.union ha)) (Q := fun s => Child (s 1).val (s 2).val (s 0).val)
      (push ⟨_,hg⟩ (fun _ => ⟨a,ha⟩))
    · unfold Child
      first_order h
    · exact fun _ => Iff.rfl
  have children (b) (hb : b ∈ A) : ∃ F ∈ M, Least M H₀ b F := by
    have lt : b.rank < a.rank := by
      obtain ⟨_,_,hp⟩ := (mem_sep.mp hb).2
      exact child_rank hp
    exact least hg (h.transitive.mem_trans hb hA)
  obtain ⟨L,hL,hl⟩ := graph_replace P G h hg A hA (by
    intro b hb
    obtain ⟨F,hF,H⟩ := children b hb
    exact ⟨F,hF,H,fun J hJ K => ZFSet.ext fun e => ⟨K.2 _ hF H.1 e,H.2 _ hJ K.1 e⟩⟩)
  let U := sUnion L
  have hU : U ∈ M := h.union hL
  have sub (F) (hf : F ∈ L) := (hl _ (h.transitive.mem_trans hf hL)).mp hf
  have ok : Correct P G M U := by
    intro e he
    obtain ⟨F,hf,heF⟩ := mem_sUnion.mp he
    obtain ⟨_,_,H⟩ := sub F hf
    obtain ⟨t,ht,hv,eq,hd⟩ := correct P G h H.1.1 e heF
    exact ⟨_,ht,hv,eq,fun z hz => mem_sUnion.mpr ⟨F,hf,hd z hz⟩⟩
  have dom (b) (hc : Child H₀ a b) : pair b (v₀ b) ∈ U := by
    have hb : b ∈ A := mem_sep.mpr ⟨by obtain ⟨_,_,hp⟩ := hc; exact child_bound hp,hc⟩
    obtain ⟨F,hF,H⟩ := children b hb
    obtain ⟨v,_,hv⟩ := H.1.2
    exact mem_sUnion.mpr ⟨F,(hl _ hF).mpr ⟨b,hb,H⟩,by rwa [← (sound P G h H.1.1 hv).2.2.1]⟩
  have hv : v₀ a ∈ M := by
    let Q (w : ZFSet.{0}) := ∃ b ∈ M, Child H₀ a b ∧ pair b w ∈ U
    have cut : (sUnion (sUnion U)).sep Q ∈ M := by
      apply h.cut (h.union (h.union hU)) (Q := fun s => ∃ b ∈ M,
        Child (s 1).val (s 2).val b ∧ pair b (s 0).val ∈ (s 3).val)
        (push ⟨_,hg⟩ (push ⟨a,ha⟩ (fun _ => ⟨_,hU⟩)))
      · unfold Child
        first_order h
      · exact fun _ => Iff.rfl
    suffices v₀ a = (sUnion (sUnion U)).sep Q by rwa [this]
    refine ZFSet.ext fun w => ?_
    rw [val_iff,mem_sep]
    exact ⟨by rintro ⟨b,hb,rfl⟩; exact ⟨right_mem (dom b hb),b,down h ha hb,hb,dom b hb⟩,
      by rintro ⟨_,b,_,hb,he⟩; exact ⟨_,hb,(entry P G ok he).2⟩⟩
  have good : Correct P G M (insert (pair a (v₀ a)) U) := by
    intro e he
    rcases mem_insert_iff.mp he with rfl|he
    · exact ⟨_,ha,hv,rfl,fun b hb => mem_insert_of_mem _ (dom b hb)⟩
    obtain ⟨t,ht,hw,eq,hd⟩ := ok _ he
    exact ⟨_,ht,hw,eq,fun b hb => mem_insert_of_mem _ (hd b hb)⟩
  refine ⟨_,h.insertMem (h.chk.toGroundBase.pair ha hv) hU,
    ⟨valid P G h good,_,hv,mem_insert _ _⟩,?_⟩
  intro J hJ H e he
  obtain ⟨w,hw,hwJ⟩ := H.2
  obtain ⟨_,_,rfl,hd⟩ := sound P G h H.1 hwJ
  rcases mem_insert_iff.mp he with rfl|he
  · exact hwJ
  obtain ⟨F,hf,heF⟩ := mem_sUnion.mp he
  obtain ⟨b,hb,Hb⟩ := sub F hf
  have he' := hd b (mem_sep.mp hb).2
  exact Hb.2 J hJ ⟨H.1,_,(sound P G h H.1 he').2.1,he'⟩ _ heF
termination_by a.rank
decreasing_by exact lt

theorem closed (hg : H₀ ∈ M) (ha : a ∈ M) : v₀ a ∈ M := by
  obtain ⟨F,_,⟨H,v,_,hv⟩,_⟩ := least P G h hg ha
  obtain ⟨_,hv',rfl,_⟩ := sound P G h H hv
  exact hv'

theorem extension_subset (hg : H₀ ∈ M) (hV : V ⊆ M) : extension P G ⊆ M := by
  intro a ha
  obtain ⟨t,ht,_,rfl⟩ := (mem_extension _ _ _).mp ha
  exact closed P G h hg (hV ht)

end Value
end IU1084
end

/- Names1084.lean -/
/-! First-order recognition of actual hereditarily valid names. -/
noncomputable section
namespace IU1084.Forcing
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}} (h : Ground M) (P : InternalForcing M)

def closedNames (C X : ZFSet.{0}) :=
  ∀ t ∈ X, ∀ e ∈ t, ∃ a ∈ X, ∃ p ∈ C, e = pair a p

def name (M C t : ZFSet.{0}) := ∃ X ∈ M, t ∈ X ∧ closedNames C X

theorem sound {X : ZFSet.{0}} (hc : closedNames P.carrier X)
    {t : ZFSet.{0}} (ht : t ∈ X) : HereditaryName P t := by
  apply (hereditaryName_iff _ _).mpr
  intro e he
  obtain ⟨a,ha,p,hp,rfl⟩ := hc t ht e he
  exact ⟨a,⟨p,hp⟩,rfl,sound hc ha⟩
termination_by t.rank
decreasing_by exact child_rank he

include h

theorem name_iff {t : ZFSet.{0}} (ht : t ∈ M) :
    name M P.carrier t ↔ HereditaryName P t := by
  constructor
  · rintro ⟨X,_,hx,hc⟩
    exact sound P hc hx
  · intro hn
    obtain ⟨A,hA,hT,ha⟩ := transitiveCover P h.chk ht
    let X := A.sep (name M P.carrier)
    have hX : X ∈ M := by
      apply h.cut hA (Q := fun s => name M (s 1).val (s 0).val)
        (fun _ => ⟨_,P.carrier_mem⟩)
      · unfold name closedNames
        first_order h
      · exact fun _ => Iff.rfl
    have inner {b : ZFSet.{0}} {p a} (ha' : a ∈ A) (he : pair b p ∈ a) : b ∈ A :=
      ha _ (ha _ (ha _ ha' _ he) _ (mem_insert _ _)) _ (mem_singleton.mpr rfl)
    have cl : closedNames P.carrier X := by
      intro a ha' e he
      obtain ⟨ha'',Y,hY,hy,hc⟩ := mem_sep.mp ha'
      obtain ⟨b,hb,p,hp,rfl⟩ := hc _ hy _ he
      exact ⟨_,mem_sep.mpr ⟨inner ha'' he,Y,hY,hb,hc⟩,p,hp,rfl⟩
    have wf := InvImage.wf (fun z : ZFSet.{0} => z.rank) wellFounded_lt
    have step : ∀ a ∈ A, HereditaryName P a → a ∈ X := by
      intro a
      apply wf.induction (C := fun b => b ∈ A → HereditaryName P b → b ∈ X)
      intro a ih ha' hn'
      have hm := h.transitive.mem_trans ha' hA
      refine mem_sep.mpr ⟨ha',_,h.insertMem hm hX,mem_insert _ _,?_⟩
      intro y hy e he
      rcases mem_insert_iff.mp hy with heq|hy
      · subst y
        obtain ⟨b,p,rfl,hb⟩ := (hereditaryName_iff P _).mp hn' _ he
        exact ⟨_,mem_insert_of_mem _ (ih b (child_rank he) (inner ha' he) hb),_,p.property,rfl⟩
      obtain ⟨b,hb,p,hp,rfl⟩ := cl _ hy _ he
      exact ⟨_,mem_insert_of_mem _ hb,p,hp,rfl⟩
    exact (mem_sep.mp (step _ hT hn)).2

end IU1084.Forcing
end

/- Formula1084.lean -/
/-! Definable forcing of every formula of the public membership language.
The negative operation tests the absence of a stronger witness. -/
noncomputable section
namespace IU1084.Forcing
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}} (h : Ground M) (P : InternalForcing M)

def deny (C O : ZFSet.{0}) (R : ZFSet.{0} → Prop) (p : ZFSet.{0}) :=
  ∀ q ∈ C, pair q p ∈ O → ¬ R q

def force (M C O : ZFSet.{0}) : Formula → (ℕ → ZFSet.{0}) → ZFSet.{0} → Prop
  | .eq i j, s, p => EqFormula.Forced M C O p (s i) (s j)
  | .mem i j, s, p => DecisionFormula.Member M C O p (s i) (s j)
  | .bot, _, _ => False
  | .imp a b, s, p => deny C O (fun q => force M C O a s q ∧ deny C O (force M C O b s) q) p
  | .all a, s, p => deny C O (fun q => ∃ t ∈ M, name M C t ∧
      deny C O (force M C O a (push t s)) q) p

def assignment (P : InternalForcing M) (s : ℕ → ZFSet.{0}) :=
  ∀ i, s i ∈ M ∧ HereditaryName P (s i)

theorem pushed {s : ℕ → ZFSet.{0}} (hs : assignment P s) {a} (ha : a ∈ M)
    (hn : HereditaryName P a) : assignment P (push a s) := by
  intro i
  cases i with
  | zero => exact ⟨ha,hn⟩
  | succ i => exact hs i

include h

theorem denyD {c o p : Env M → ZFSet.{0}} (hc : TermD M c) (ho : TermD M o) (hp : TermD M p)
    {F : Env M → ZFSet.{0} → Prop} (hf : D (fun s => F (tail s) (s 0).val)) :
    D (fun s => deny (c s) (o s) (F s) (p s)) := by
  unfold deny
  apply TermD.ball h hc
  exact ((TermD.pairD h (TermD.var 0) hp.lift).mem ho.lift).imp hf.neg

theorem namesD (c x : ℕ) : D (fun s : Env M => name M (s c).val (s x).val) := by
  unfold name closedNames
  first_order h

set_option maxHeartbeats 1500000

theorem forceD (f : Formula) (c o p : ℕ) (v : ℕ → ℕ) :
    D (fun s : Env M => force M (s c).val (s o).val f (fun i => (s (v i)).val) (s p).val) := by
  induction f generalizing c o p v with
  | eq i j =>
    unfold force EqFormula.Forced EqFormula.Post EqFormula.Side
    first_order h
  | mem i j =>
    unfold force DecisionFormula.Member DecisionFormula.Witness EqFormula.Forced
      EqFormula.Post EqFormula.Side
    first_order h
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp a b ih jh =>
    simp only [force]
    apply denyD h (TermD.var c) (TermD.var o) (TermD.var p)
    apply D.conj
    · exact ih (c+1) (o+1) 0 (fun i => v i + 1)
    · apply denyD h (TermD.var (c+1)) (TermD.var (o+1)) (TermD.var 0)
      exact jh (c+2) (o+2) 0 (fun i => v i + 2)
  | all a ih =>
    simp only [force]
    apply denyD h (TermD.var c) (TermD.var o) (TermD.var p)
    apply D.ex
    apply D.conj
    · exact namesD h (c+2) 0
    · apply denyD h (TermD.var (c+2)) (TermD.var (o+2)) (TermD.var 1)
      apply D.congr (ih (c+3) (o+3) 0 (push 1 (fun i => v i + 3)))
      intro s
      have e : (fun i => (s (push 1 (fun i => v i + 3) i)).val) =
          push (s 1).val (fun i => (s (v i + 3)).val) := by
        funext i
        cases i <;> rfl
      rw [e]
      exact Iff.rfl

end IU1084.Forcing
end

/- Truth1084.lean -/
noncomputable section
namespace IU1084.Forcing
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}} (h : Ground M) (P : InternalForcing M)
variable {G : Set P.Conditions} {s : ℕ → ZFSet.{0}}

def Hits (P : InternalForcing M) (G : Set P.Conditions) (R : ZFSet.{0} → Prop) :=
  ∃ p ∈ G, R p.val

def Stable (P : InternalForcing M) (R : ZFSet.{0} → Prop) :=
  ∀ p q : P.Conditions, P.le q p → R p.val → R q.val

abbrev avoids (P : InternalForcing M) := deny P.carrier P.orderCode
abbrev forces (P : InternalForcing M) := force M P.carrier P.orderCode

theorem anti (R : ZFSet.{0} → Prop) : Stable P (avoids P R) := by
  intro p q hqp hp r hr hq
  exact hp r hr (P.trans (p := ⟨r,hr⟩) hq hqp)

theorem hits_and (hg : Generic P G) {R S : ZFSet.{0} → Prop}
    (hr : Stable P R) (hs : Stable P S) :
    Hits P G (fun x => R x ∧ S x) ↔ Hits P G R ∧ Hits P G S := by
  constructor
  · rintro ⟨p,hp,h₁,h₂⟩
    exact ⟨⟨p,hp,h₁⟩,p,hp,h₂⟩
  · rintro ⟨⟨p,hp,h₁⟩,q,hq,h₂⟩
    obtain ⟨r,hr',a,b⟩ := hg.directed hp hq
    exact ⟨r,hr',hr _ _ a h₁,hs _ _ b h₂⟩

def params (hs : assignment P s) : Env M :=
  push ⟨_,P.carrier_mem⟩ (push ⟨_,P.order_mem⟩ (fun i => ⟨s i,(hs i).1⟩))

include h

theorem stable (f : Formula) (hs : assignment P s) : Stable P (forces P f s) := by
  cases f with
  | eq i j =>
    intro p q hq hp
    exact (internalEq_iff P h.table.toEqFragment q (hs i).1 (hs j).1).mpr
      (atomicForcesEq_mono hq ((internalEq_iff P h.table.toEqFragment p (hs i).1 (hs j).1).mp hp))
  | mem i j =>
    intro p q hq hp
    exact (DecisionFormula.member_iff P h.table.toEqFragment q (hs i).1 (hs j).1).mpr
      (atomicForcesMem_mono hq
        ((DecisionFormula.member_iff P h.table.toEqFragment p (hs i).1 (hs j).1).mp hp))
  | bot => exact fun _ _ _ hp => hp
  | imp a b => exact anti P _
  | all a => exact anti P _

theorem decide (hg : Generic P G) {R : ZFSet.{0} → Prop}
    (hr : Stable P R) (hc : DecisionFormula.Separate M P.carrier R) :
    Hits P G (avoids P R) ↔ ¬ Hits P G R := by
  obtain ⟨B,hb,_,H⟩ := DecisionFormula.coded P hc (f := fun p => R p.val) (fun _ => Iff.rfl)
  let good := fun p => p ∈ B ∨ deny P.carrier P.orderCode (· ∈ B) p
  have hd : P.carrier.sep good ∈ M := by
    apply h.cut P.carrier_mem (Q := fun s => (s 0).val ∈ (s 1).val ∨
      deny (s 2).val (s 3).val (· ∈ (s 1).val) (s 0).val)
      (push ⟨_,hb⟩ (push ⟨_,P.carrier_mem⟩ (fun _ => ⟨_,P.order_mem⟩)))
    · unfold deny
      first_order h
    · exact fun _ => Iff.rfl
  constructor
  · rintro ⟨p,hp,hn⟩ ⟨q,hq,hR⟩
    obtain ⟨r,_,hrp,hrq⟩ := hg.directed hp hq
    exact hn _ r.property hrp (hr _ _ hrq hR)
  · intro hn
    obtain ⟨p,hp,hd'⟩ := hg.meets hd (fun _ h' => (mem_sep.mp h').1) (by
      intro p
      by_cases he : ∃ q : P.Conditions, P.le q p ∧ q.val ∈ B
      · obtain ⟨q,hq,hB⟩ := he
        exact ⟨q,hq,mem_sep.mpr ⟨q.property,.inl hB⟩⟩
      · exact ⟨p,P.refl p,mem_sep.mpr ⟨p.property,.inr fun q hq hpq hB =>
          he ⟨⟨q,hq⟩,hpq,hB⟩⟩⟩)
    rcases (mem_sep.mp hd').2 with hp'|hp'
    · exact (hn ⟨p,hp,(H p).mp hp'⟩).elim
    · exact ⟨p,hp,fun q hq hqp hR => hp' _ hq hqp ((H ⟨q,hq⟩).mpr hR)⟩

theorem cut (f : Formula) (hs : assignment P s) :
    DecisionFormula.Separate M P.carrier (forces P f s) :=
  h.separate P.carrier_mem (params P hs) (forceD h f 1 2 0 (· + 3)) (fun _ => Iff.rfl)

theorem imp_cut (a b : Formula) (hs : assignment P s) :
    DecisionFormula.Separate M P.carrier
      (fun p => forces P a s p ∧ avoids P (forces P b s) p) := by
  apply h.separate P.carrier_mem (params P hs) (Q := fun u =>
    force M (u 1).val (u 2).val a (fun i => (u (i+3)).val) (u 0).val ∧
    deny (u 1).val (u 2).val (force M (u 1).val (u 2).val b (fun i => (u (i+3)).val)) (u 0).val)
  · apply D.conj (forceD h a 1 2 0 (· + 3))
    apply denyD h (TermD.var 1) (TermD.var 2) (TermD.var 0)
    exact forceD h b 2 3 0 (· + 4)
  · exact fun _ => Iff.rfl

theorem all_cut (a : Formula) (hs : assignment P s) :
    DecisionFormula.Separate M P.carrier
      (fun p => ∃ t ∈ M, name M P.carrier t ∧ avoids P (forces P a (push t s)) p) := by
  apply h.separate P.carrier_mem (params P hs) (Q := fun u =>
    ∃ t ∈ M, name M (u 1).val t ∧ deny (u 1).val (u 2).val
      (force M (u 1).val (u 2).val a (push t (fun i => (u (i+3)).val))) (u 0).val)
  · apply D.ex
    apply D.conj (namesD h 2 0)
    apply denyD h (TermD.var 2) (TermD.var 3) (TermD.var 1)
    apply D.congr (forceD h a 3 4 0 (push 1 (· + 5)))
    intro u
    have e : (fun i => (u (push 1 (· + 5) i)).val) =
        push (u 1).val (fun i => (u (i+5)).val) := by funext i; cases i <;> rfl
    rw [e]
    exact Iff.rfl
  · exact fun _ => Iff.rfl

theorem negative (hg : Generic P G) (f : Formula) (hs : assignment P s) :
    Hits P G (avoids P (forces P f s)) ↔ ¬ Hits P G (forces P f s) :=
  decide h P hg (stable h P f hs) (cut h P f hs)

omit h in
def evalEnv (G : Set P.Conditions) (hs : assignment P s) : Env (extension P G) :=
  fun i => ⟨val P G (s i),(mem_extension _ _ _).mpr ⟨_,(hs i).1,(hs i).2,rfl⟩⟩

omit h in
theorem eval_push (G : Set P.Conditions) (hs : assignment P s)
    {t} (ht : t ∈ M) (hn : HereditaryName P t) :
    evalEnv P G (pushed P hs ht hn) =
      push ⟨val P G t,(mem_extension _ _ _).mpr ⟨_,ht,hn,rfl⟩⟩ (evalEnv P G hs) := by
  funext i
  cases i <;> rfl

theorem truth (hg : Generic P G) (f : Formula) (hs : assignment P s) :
    f.holds belongs (evalEnv P G hs) ↔ Hits P G (forces P f s) := by
  induction f generalizing s with
  | eq i j =>
    rw [Formula.holds,Subtype.ext_iff]
    exact (ground_atomic_eq P h.models hg (hs i).1 (hs j).1).trans
      (exists_congr fun p => and_congr_right fun _ =>
        (internalEq_iff P h.table.toEqFragment p (hs i).1 (hs j).1).symm)
  | mem i j =>
    exact (ground_atomic_mem P h.models hg (hs i).1 (hs j).1).trans
      (exists_congr fun p => and_congr_right fun _ =>
        (DecisionFormula.member_iff P h.table.toEqFragment p (hs i).1 (hs j).1).symm)
  | bot =>
    exact ⟨False.elim,fun ⟨_,_,h'⟩ => h'⟩
  | imp a b ih jh =>
    have H := decide h P hg (hc := imp_cut h P a b hs) (fun p q hq H =>
      ⟨stable h P a hs p q hq H.1,anti P _ p q hq H.2⟩)
    rw [Formula.holds,ih hs,jh hs]
    refine Iff.trans ?_ H.symm
    rw [hits_and P hg (stable h P a hs) (anti P _),negative h P hg b hs]
    tauto
  | all a ih =>
    have H := decide h P hg (hc := all_cut h P a hs) (by
      rintro p q hq ⟨t,ht,hn,hh⟩
      exact ⟨t,ht,hn,anti P _ p q hq hh⟩)
    rw [Formula.holds]
    refine Iff.trans ?_ H.symm
    constructor
    · rintro ha ⟨p,hp,t,ht,hn,hh⟩
      have n := (name_iff h P ht).mp hn
      apply (negative h P hg a (pushed P hs ht n)).mp ⟨p,hp,hh⟩
      apply (ih (pushed P hs ht n)).mp
      rw [eval_push P G hs ht n]
      exact ha _
    · rintro hn ⟨w,hw⟩
      obtain ⟨t,ht,hn',rfl⟩ := (mem_extension _ _ _).mp hw
      rw [← eval_push P G hs ht hn',ih]
      by_contra he
      obtain ⟨p,hp,hh⟩ := (negative h P hg a (pushed P hs ht hn')).mpr he
      exact hn ⟨p,hp,t,ht,(name_iff h P ht).mpr hn',hh⟩

end IU1084.Forcing
end

/- Schemes1084.lean -/
/-! Relativized separation at all parameters. The second scheme uses
collection only in the ground, on the pairs of a name and a condition. -/
noncomputable section
namespace IU1084.Forcing
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}} (h : Ground M) (P : InternalForcing M)
variable {G : Set P.Conditions} {s : ℕ → ZFSet.{0}}

def Separation (W : ZFSet.{0}) := ∀ (p : Formula) (s : Env W) (a : ↥W),
  ∃ b : ↥W, ∀ x : ↥W, belongs x b ↔ belongs x a ∧ p.holds belongs (push x s)

def Replacement (W : ZFSet.{0}) := ∀ (p : Formula) (s : Env W) (a : ↥W),
  (∀ x : ↥W, belongs x a → ∃! y : ↥W, p.holds belongs (push y (push x s))) →
    ∃ b : ↥W, ∀ y : ↥W, belongs y b ↔
      ∃ x : ↥W, belongs x a ∧ p.holds belongs (push y (push x s))

/-- Relativized ground collection for first-order formulas. -/
def Collection (W : ZFSet.{0}) := ∀ (p : Formula) (s : Env W) (a : ↥W),
  ∃ b : ↥W, ∀ x : ↥W, belongs x a →
    (∃ y : ↥W, p.holds belongs (push y (push x s))) →
      ∃ y : ↥W, belongs y b ∧ p.holds belongs (push y (push x s))

theorem collect {R : ZFSet.{0} → ZFSet.{0} → Prop} {Q : Env M → Prop}
    (hc : Collection M) {A} (ha : A ∈ M) (w : Env M)
    (hd : D Q) (he : ∀ x y : ↥M, Q (push y (push x w)) ↔ R x.val y.val) :
    ∃ B ∈ M, ∀ x ∈ A, x ∈ M → (∃ y ∈ M, R x y) → ∃ y ∈ B, R x y := by
  obtain ⟨p,hp⟩ := hd
  obtain ⟨b,hb⟩ := hc p w ⟨A,ha⟩
  refine ⟨_,b.property,?_⟩
  rintro x hx hm ⟨y,hy,r⟩
  obtain ⟨z,hz,H⟩ := hb ⟨x,hm⟩ hx ⟨⟨y,hy⟩,(hp _).mpr ((he _ _).mpr r)⟩
  exact ⟨_,hz,(he _ _).mp ((hp _).mp H)⟩

theorem liftEnv (G : Set P.Conditions) (u : Env (extension P G)) :
    ∃ s : ℕ → ZFSet.{0}, ∃ hs : assignment P s, u = evalEnv P G hs := by
  choose s hs using fun i => (mem_extension P G _).mp (u i).property
  exact ⟨s,fun i => ⟨(hs i).1,(hs i).2.1⟩,funext fun i => Subtype.ext (hs i).2.2⟩

include h

theorem separation (hg : Generic P G) : Separation (extension P G) := by
  rintro f u ⟨a,ha⟩
  obtain ⟨s,hs,rfl⟩ := liftEnv P G u
  obtain ⟨t,ht,hn,rfl⟩ := (mem_extension _ _ _).mp ha
  let A := prod (sUnion (sUnion t)) P.carrier
  have ha' : A ∈ M := h.chk.toGroundBase.prod (h.union (h.union ht)) P.carrier_mem
  let B := A.sep (fun e => ∃ x ∈ M, ∃ p ∈ P.carrier, ∃ q ∈ P.carrier,
    pair x p ∈ t ∧ pair q p ∈ P.orderCode ∧ e = pair x q ∧ forces P f (push x s) q)
  have hb : B ∈ M := by
    apply h.cut ha' (push ⟨_,ht⟩ (params P hs)) (Q := fun u =>
      ∃ x ∈ M, ∃ p ∈ (u 2).val, ∃ q ∈ (u 2).val,
      pair x p ∈ (u 1).val ∧ pair q p ∈ (u 3).val ∧ (u 0).val = pair x q ∧
      force M (u 2).val (u 3).val f (push x (fun i => (u (i+4)).val)) q)
    · apply D.ex
      apply TermD.bex h (TermD.var 3)
      apply TermD.bex h (TermD.var 4)
      apply D.conj
      · first_order h
      apply D.conj
      · first_order h
      apply D.conj
      · first_order h
      apply D.congr (forceD h f 5 6 0 (push 2 (· + 7)))
      intro w
      have e : (fun i => (w (push 2 (· + 7) i)).val) =
          push (w 2).val (fun i => (w (i+7)).val) := by funext i; cases i <;> rfl
      rw [e]
      exact Iff.rfl
    · exact fun _ => Iff.rfl
  have hbn : HereditaryName P B := by
    apply (hereditaryName_iff _ _).mpr
    intro e he
    obtain ⟨x,_,p,_,q,hq,hxp,_,rfl,_⟩ := (mem_sep.mp he).2
    exact ⟨x,⟨q,hq⟩,rfl,hereditary_child P hn hxp⟩
  refine ⟨⟨_,(mem_extension P G _).mpr ⟨B,hb,hbn,rfl⟩⟩,?_⟩
  rintro ⟨y,hy⟩
  change y ∈ val P G B ↔ y ∈ val P G t ∧ _
  rw [mem_val,mem_val]
  constructor
  · rintro ⟨x,q,hx,hq,rfl⟩
    obtain ⟨z,hz,p,hp,r,_,hzp,hqp,e,H⟩ := (mem_sep.mp hx).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    refine ⟨⟨x,⟨p,hp⟩,hzp,hg.upward hq hqp,rfl⟩,?_⟩
    have HH := (truth h P hg f (pushed P hs hz (hereditary_child P hn hzp))).mpr ⟨q,hq,H⟩
    rw [eval_push P G hs hz (hereditary_child P hn hzp)] at HH
    exact HH
  · rintro ⟨⟨x,p,hxp,hp,rfl⟩,hy'⟩
    have hxm := P.child_mem ht hxp
    have hxn := hereditary_child P hn hxp
    rw [← eval_push P G hs hxm hxn,truth h P hg] at hy'
    obtain ⟨q,hq,H⟩ := hy'
    obtain ⟨r,hr,hrp,hrq⟩ := hg.directed hp hq
    refine ⟨x,r,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨child_bound hxp,r.property⟩,
      x,hxm,_,p.property,_,r.property,hxp,hrp,rfl,?_⟩,hr,rfl⟩
    exact stable h P f (pushed P hs hxm hxn) q r hrq H

end IU1084.Forcing

namespace IU1084.Forcing
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}} (h : Ground M) (P : InternalForcing M)
variable {G : Set P.Conditions} {s : ℕ → ZFSet.{0}}
include h

theorem doubleD (f : Formula) (c o y x p k : ℕ) :
    D (fun u : Env M => force M (u c).val (u o).val f
      (push (u y).val (push (u x).val (fun i => (u (i+k)).val))) (u p).val) := by
  apply D.congr (forceD h f c o p (push y (push x (· + k))))
  intro w
  have e : (fun i => (w (push y (push x (· + k)) i)).val) =
      push (w y).val (push (w x).val (fun i => (w (i+k)).val)) := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  rw [e]

theorem replacement (hc : Collection M) (hg : Generic P G) : Replacement (extension P G) := by
  rintro f u ⟨a,ha⟩ H
  obtain ⟨s,hs,rfl⟩ := liftEnv P G u
  obtain ⟨t,ht,hn,rfl⟩ := (mem_extension _ _ _).mp ha
  let A := prod (sUnion (sUnion t)) P.carrier
  have ha' : A ∈ M := h.chk.toGroundBase.prod (h.union (h.union ht)) P.carrier_mem
  let R (e y : ZFSet.{0}) := ∃ x ∈ M, ∃ q ∈ P.carrier, e = pair x q ∧
    name M P.carrier y ∧ forces P f (push y (push x s)) q
  obtain ⟨K,hK,hk⟩ := collect (R := R) hc ha' (params P hs)
    (Q := fun u => ∃ x ∈ M, ∃ q ∈ (u 2).val, (u 1).val = pair x q ∧
      name M (u 2).val (u 0).val ∧ force M (u 2).val (u 3).val f
        (push (u 0).val (push x (fun i => (u (i+4)).val))) q) (by
        apply D.ex
        apply TermD.bex h (TermD.var 3)
        apply D.conj
        · first_order h
        exact (namesD h 4 2).conj (doubleD h f 4 5 2 1 0 6)) (fun _ _ => Iff.rfl)
  let B := (prod K P.carrier).sep (fun e => ∃ x ∈ M, ∃ p ∈ P.carrier, ∃ q ∈ P.carrier,
    ∃ y ∈ M, pair x p ∈ t ∧ pair q p ∈ P.orderCode ∧ e = pair y q ∧
      name M P.carrier y ∧ forces P f (push y (push x s)) q)
  have hb : B ∈ M := by
    apply h.cut (h.chk.toGroundBase.prod hK P.carrier_mem) (push ⟨_,ht⟩ (params P hs))
      (Q := fun u => ∃ x ∈ M, ∃ p ∈ (u 2).val, ∃ q ∈ (u 2).val, ∃ y ∈ M,
        pair x p ∈ (u 1).val ∧ pair q p ∈ (u 3).val ∧ (u 0).val = pair y q ∧
        name M (u 2).val y ∧ force M (u 2).val (u 3).val f
          (push y (push x (fun i => (u (i+4)).val))) q)
    · apply D.ex
      apply TermD.bex h (TermD.var 3)
      apply TermD.bex h (TermD.var 4)
      apply D.ex
      apply D.conj
      · first_order h
      apply D.conj
      · first_order h
      apply D.conj
      · first_order h
      exact (namesD h 6 0).conj (doubleD h f 6 7 0 3 1 8)
    · exact fun _ => Iff.rfl
  have hbn : HereditaryName P B := by
    apply (hereditaryName_iff _ _).mpr
    intro e he
    obtain ⟨_,_,_,_,q,hq,y,hy,_,_,rfl,n,_⟩ := (mem_sep.mp he).2
    exact ⟨y,⟨q,hq⟩,rfl,(name_iff h P hy).mp n⟩
  refine ⟨⟨_,(mem_extension P G _).mpr ⟨B,hb,hbn,rfl⟩⟩,?_⟩
  rintro ⟨v,hv⟩
  change v ∈ val P G B ↔ _
  rw [mem_val]
  constructor
  · rintro ⟨y,q,hy,hq,rfl⟩
    obtain ⟨x,hx,p,hp,r,_,y',hy',hxp,hqp,eq,n,H'⟩ := (mem_sep.mp hy).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    have nx := hereditary_child P hn hxp
    have ny := (name_iff h P hy').mp n
    have hxs := pushed P hs hx nx
    refine ⟨⟨_,(mem_extension _ _ _).mpr ⟨x,hx,nx,rfl⟩⟩,
      (mem_val _ _ _ _).mpr ⟨x,⟨p,hp⟩,hxp,hg.upward hq hqp,rfl⟩,?_⟩
    have L := (truth h P hg f (pushed P hxs hy' ny)).mpr ⟨q,hq,H'⟩
    rw [eval_push P G hxs hy' ny] at L
    rw [eval_push P G hs hx nx] at L
    exact L
  · rintro ⟨⟨a',ha''⟩,hin,hf⟩
    obtain ⟨x,p,hxp,hp,rfl⟩ := (mem_val P G t a').mp hin
    obtain ⟨y,hy,ny,rfl⟩ := (mem_extension _ _ _).mp hv
    have hx := P.child_mem ht hxp
    have nx := hereditary_child P hn hxp
    have hxs := pushed P hs hx nx
    have hys := pushed P hxs hy ny
    have hforce : Hits P G (forces P f (push y (push x s))) := by
      apply (truth h P hg f hys).mp
      rw [eval_push P G hxs hy ny]
      rw [eval_push P G hs hx nx]
      exact hf
    obtain ⟨q,hq,hf'⟩ := hforce
    obtain ⟨r,hr,hrp,hrq⟩ := hg.directed hp hq
    have he : pair x r.val ∈ A := pair_mem_prod.mpr ⟨child_bound hxp,r.property⟩
    obtain ⟨w,hw,x',_,r',_,eq,nw,fw⟩ := hk _ he (h.transitive.mem_trans he ha')
      ⟨y,hy,x,hx,_,r.property,rfl,(name_iff h P hy).mpr ny,stable h P f hys q r hrq hf'⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    have hwm := h.transitive.mem_trans hw hK
    have hwn := (name_iff h P hwm).mp nw
    refine ⟨w,r,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hw,r.property⟩,
      x,hx,_,p.property,_,r.property,w,hwm,hxp,hrp,rfl,nw,fw⟩,hr,?_⟩
    have H' := (truth h P hg f (pushed P hxs hwm hwn)).mpr ⟨r,hr,fw⟩
    rw [eval_push P G hxs hwm hwn] at H'
    rw [eval_push P G hs hx nx] at H'
    exact congrArg Subtype.val ((H ⟨_,ha''⟩ hin).unique hf H')

end IU1084.Forcing
end

/- Levels1084.lean -/
/-! Scott's trick for Collection. The index of a level can be an arbitrary
set, not necessarily an ordinal of the model. The graph equations are
first order and do not use rank as a parameter. -/
noncomputable section
namespace IU1084.Levels
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}} (h : Ground M)
variable {a v F : ZFSet.{0}}

def level (M x : ZFSet.{0}) := M.sep (fun z => z.rank < x.rank)

def Sub (x y : ZFSet.{0}) := ∀ t ∈ x, t ∈ y

def Valid (M F : ZFSet.{0}) :=
  ∀ e ∈ F, ∃ x ∈ M, ∃ y ∈ M, e = pair x y ∧
    (∀ t ∈ x, ∃ u ∈ M, pair t u ∈ F) ∧
    ∀ z ∈ M, z ∈ y ↔ ∃ t ∈ x, ∃ u ∈ M, pair t u ∈ F ∧ Sub z u

def Covers (M x F : ZFSet.{0}) :=
  Valid M F ∧ ∃ y ∈ M, pair x y ∈ F

def Least (M x F : ZFSet.{0}) :=
  Covers M x F ∧ ∀ J ∈ M, Covers M x J → Sub F J

def Level (M x y : ZFSet.{0}) :=
  ∃ F ∈ M, Valid M F ∧ pair x y ∈ F

def Correct (M F : ZFSet.{0}) :=
  ∀ e ∈ F, ∃ x ∈ M, level M x ∈ M ∧ e = pair x (level M x) ∧
    ∀ t ∈ x, pair t (level M t) ∈ F

theorem entry (H : Correct M F) (hp : pair a v ∈ F) : v ∈ M ∧ v = level M a := by
  obtain ⟨x,_,hy,e,_⟩ := H _ hp
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨hy,rfl⟩

include h

theorem level_iff {x z : ZFSet.{0}} (hz : z ∈ M) :
    z ∈ level M x ↔ ∃ t ∈ x, Sub z (level M t) := by
  rw [level,mem_sep,and_iff_right hz,lt_rank_iff]
  exact exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun hs _ he => mem_sep.mpr ⟨h.transitive.mem_trans he hz,rank_le_iff.mp hs he⟩,
      fun hs => rank_le_iff.mpr (fun _ he => (mem_sep.mp (hs _ he)).2)⟩

theorem sound (H : Valid M F) (hp : pair a v ∈ F) : v = level M a := by
  induction a using ZFSet.inductionOn generalizing v with
  | _ a ih =>
    obtain ⟨x,_,y,hy,e,hd,hs⟩ := H _ hp
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    refine ZFSet.ext fun z => ?_
    constructor
    · intro hz
      have hm := h.transitive.mem_trans hz hy
      obtain ⟨t,ht,u,_,hu,H'⟩ := (hs _ hm).mp hz
      exact (level_iff h hm).mpr ⟨_,ht,by rwa [← ih t ht hu]⟩
    · intro hz
      have hm := (mem_sep.mp hz).1
      obtain ⟨t,ht,H'⟩ := (level_iff h hm).mp hz
      obtain ⟨u,hu,hp'⟩ := hd t ht
      exact (hs _ hm).mpr ⟨_,ht,_,hu,hp',by rwa [ih _ ht hp']⟩

theorem correct (H : Valid M F) : Correct M F := by
  intro e he
  obtain ⟨x,hx,y,hy,rfl,hd,_⟩ := H _ he
  obtain rfl := sound h H he
  refine ⟨x,hx,hy,rfl,fun t ht => ?_⟩
  obtain ⟨_,_,hu⟩ := hd t ht
  rwa [← sound h H hu]

theorem valid (H : Correct M F) : Valid M F := by
  intro e he
  obtain ⟨x,hx,hy,rfl,hd⟩ := H _ he
  refine ⟨x,hx,_,hy,rfl,fun t ht => ⟨_,(entry H (hd t ht)).1,hd t ht⟩,?_⟩
  intro z hz
  rw [level_iff h hz]
  exact exists_congr fun t => and_congr_right fun ht =>
    ⟨fun hh => ⟨_,(entry H (hd t ht)).1,hd t ht,hh⟩,
      by rintro ⟨u,_,hu,hh⟩; rwa [← (entry H hu).2]⟩

theorem assemble (ha : a ∈ M) (hF : F ∈ M) (hf : Correct M F)
    (hd : ∀ t ∈ a, pair t (level M t) ∈ F) : level M a ∈ M := by
  let R (t v : ZFSet.{0}) := ∃ u ∈ M, pair t u ∈ F ∧ ∀ z ∈ M, z ∈ v ↔ Sub z u
  have rep : CheckFormula.Replace M R := by
    apply h.replacement (Q := fun s => ∃ u ∈ M, pair (s 1).val u ∈ (s 2).val ∧
      ∀ z ∈ M, z ∈ (s 0).val ↔ Sub z u) (fun _ => ⟨_,hF⟩)
    · unfold Sub
      first_order h
    · exact fun _ _ => Iff.rfl
  obtain ⟨B,hB,H⟩ := rep a ha (by
    intro t ht
    have hu := (entry hf (hd t ht)).1
    obtain ⟨v,hv,HV⟩ := h.power hu
    refine ⟨_,hv,⟨_,hu,hd t ht,HV⟩,?_⟩
    rintro w hw ⟨u,_,he,H'⟩
    obtain rfl := (entry hf he).2
    exact ZFSet.ext fun z => ⟨fun hz => (HV z (h.transitive.mem_trans hz hw)).mpr
      ((H' _ (h.transitive.mem_trans hz hw)).mp hz),fun hz =>
        (H' _ (h.transitive.mem_trans hz hv)).mpr ((HV _ (h.transitive.mem_trans hz hv)).mp hz)⟩)
  suffices level M a = sUnion B by rw [this]; exact h.union hB
  refine ZFSet.ext fun z => ?_
  rw [mem_sUnion]
  constructor
  · intro hz
    have hm := (mem_sep.mp hz).1
    obtain ⟨t,ht,H'⟩ := (level_iff h hm).mp hz
    have hu := (entry hf (hd t ht)).1
    obtain ⟨v,hv,HV⟩ := h.power hu
    exact ⟨_,(H v hv).mpr ⟨_,ht,_,hu,hd t ht,HV⟩,(HV _ hm).mpr H'⟩
  · rintro ⟨v,hv,hz⟩
    have hv' := h.transitive.mem_trans hv hB
    have hm := h.transitive.mem_trans hz hv'
    obtain ⟨t,ht,u,_,he,H'⟩ := (H v hv').mp hv
    obtain rfl := (entry hf he).2
    exact (level_iff h hm).mpr ⟨_,ht,(H' _ hm).mp hz⟩

set_option maxHeartbeats 1000000

theorem least (ha : a ∈ M) : ∃ F ∈ M, Least M a F := by
  have rep : CheckFormula.Replace M (Least M) := by
    apply h.replacement (Q := fun s => Least M (s 1).val (s 0).val)
      (fun _ => ⟨_,h.empty⟩)
    · unfold Least Covers Valid Sub
      first_order h
    · exact fun _ _ => Iff.rfl
  induction a using ZFSet.inductionOn with
  | _ a ih =>
    have child (t) (ht : t ∈ a) := ih t ht (h.transitive.mem_trans ht ha)
    obtain ⟨B,hB,H⟩ := rep a ha (by
      intro t ht
      obtain ⟨F,hF,hf⟩ := child t ht
      exact ⟨_,hF,hf,fun J hJ hj =>
        ZFSet.ext fun e => ⟨hj.2 _ hF hf.1 e,hf.2 _ hJ hj.1 e⟩⟩)
    have sub (F) (hf : F ∈ B) := (H F (h.transitive.mem_trans hf hB)).mp hf
    have hU := h.union hB
    have hu : Correct M (sUnion B) := by
      intro e he
      obtain ⟨F,hf,heF⟩ := mem_sUnion.mp he
      obtain ⟨_,_,h'⟩ := sub F hf
      obtain ⟨x,hx,hy,ee,hd⟩ := correct h h'.1.1 _ heF
      exact ⟨_,hx,hy,ee,fun t ht => mem_sUnion.mpr ⟨_,hf,hd t ht⟩⟩
    have dom (t) (ht : t ∈ a) : pair t (level M t) ∈ sUnion B := by
      obtain ⟨F,hF,hf⟩ := child t ht
      obtain ⟨v,_,hv⟩ := hf.1.2
      exact mem_sUnion.mpr ⟨_,(H _ hF).mpr ⟨_,ht,hf⟩,by rwa [← sound h hf.1.1 hv]⟩
    have hv := assemble h ha hU hu dom
    have good : Correct M (insert (pair a (level M a)) (sUnion B)) := by
      intro e he
      rcases mem_insert_iff.mp he with rfl|he
      · exact ⟨_,ha,hv,rfl,fun t ht => mem_insert_of_mem _ (dom t ht)⟩
      obtain ⟨x,hx,hy,ee,hd⟩ := hu e he
      exact ⟨_,hx,hy,ee,fun t ht => mem_insert_of_mem _ (hd t ht)⟩
    refine ⟨_,h.insertMem (h.chk.toGroundBase.pair ha hv) hU,
      ⟨valid h good,_,hv,mem_insert _ _⟩,?_⟩
    intro J hJ hj e he
    obtain ⟨v,_,heJ⟩ := hj.2
    obtain ⟨_,_,_,ee,hd⟩ := correct h hj.1 _ heJ
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ee
    rcases mem_insert_iff.mp he with rfl|he
    · exact heJ
    obtain ⟨F,hf,heF⟩ := mem_sUnion.mp he
    obtain ⟨t,ht,h'⟩ := sub F hf
    exact h'.2 J hJ ⟨hj.1,_,(entry (correct h hj.1) (hd t ht)).1,hd t ht⟩ e heF

theorem recognized (ha : a ∈ M) : level M a ∈ M ∧ Level M a (level M a) := by
  obtain ⟨F,hF,⟨hf,v,hv,hp⟩,_⟩ := least h ha
  obtain rfl := sound h hf hp
  exact ⟨hv,F,hF,hf,hp⟩

theorem unique (H : Level M a v) : v = level M a := by
  obtain ⟨_,_,hf,hp⟩ := H
  exact sound h hf hp

end IU1084.Levels
end

/- Collection1084.lean -/
/-! First-order Collection from the given ZFC schemes, with no external
choice function imported into the set. -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}}

namespace D
theorem allSub {F : Env M → (↥M) → Prop}
    (h : D (fun s : Env M => F (tail s) (s 0))) : D (fun s => ∀ x : ↥M, F s x) := by
  obtain ⟨p,h⟩ := h
  exact ⟨.all p,fun s => forall_congr' fun x => h (push x s)⟩

theorem exSub {F : Env M → (↥M) → Prop}
    (h : D (fun s : Env M => F (tail s) (s 0))) : D (fun s => ∃ x : ↥M, F s x) :=
  (allSub (F := fun s x => ¬ F s x) h.neg).neg.congr fun _ => by simp

theorem holds (p : Formula) (r : ℕ → ℕ) :
    D (fun u : Env M => p.holds belongs (fun i => u (r i))) := by
  induction p generalizing r with
  | eq i j => exact ⟨.eq (r i) (r j),fun _ => Iff.rfl⟩
  | mem i j => exact D.mem _ _
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp p q ih jh => exact (ih r).imp (jh r)
  | all p ih =>
    simp only [Formula.holds]
    apply allSub
    apply D.congr (ih (push 0 (fun i => r i + 1)))
    intro s
    have e : (fun i => s (push 0 (fun j => r j + 1) i)) =
        push (s 0) (fun j => s (r j + 1)) := by funext i; cases i <;> rfl
    rw [e]
    exact Iff.rfl

theorem two (p : Formula) (y x k : ℕ) :
    D (fun u : Env M => p.holds belongs (push (u y) (push (u x) (fun i => u (i+k))))) := by
  apply D.congr (holds p (push y (push x (· + k))))
  intro u
  have e : (fun i => u (push y (push x (· + k)) i)) =
      push (u y) (push (u x) (fun i => u (i+k))) := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  rw [e]

end D

namespace Levels
def eligible (p : Formula) (s : Env M) (x y : ↥M) : Prop :=
  (∃ a : ↥M, Level M a.val y.val) ∧
    ∃ z : ↥M, z.val ∈ y.val ∧ p.holds belongs (push z (push x s))

def minimal (p : Formula) (s : Env M) (x y : ↥M) : Prop :=
  (eligible p s x y ∧ ∀ b : ↥M, eligible p s x b → Sub y.val b.val) ∨
    ((¬ ∃ b : ↥M, eligible p s x b) ∧ ∀ t ∈ y.val, ¬ t = t)

variable (h : Ground M)
include h

theorem eligibleD (p : Formula) (x y k : ℕ) :
    D (fun u : Env M => eligible p (fun i => u (i+k)) (u x) (u y)) := by
  unfold eligible
  apply D.conj
  · apply D.exSub
    unfold Level Valid Sub
    first_order h
  · apply D.exSub
    exact (D.mem 0 (y+1)).conj (D.two p 0 (x+1) (k+1))

theorem minimalD (p : Formula) :
    D (fun u : Env M => minimal p (fun i => u (i+2)) (u 1) (u 0)) := by
  unfold minimal
  apply D.disj
  · apply D.conj (eligibleD h p 1 0 2)
    apply D.allSub
    apply D.imp (eligibleD h p 2 0 3)
    unfold Sub
    first_order h
  · apply D.conj
    · apply D.neg
      apply D.exSub
      exact eligibleD h p 2 0 3
    · first_order h

theorem bounded (p : Formula) (s : Env M) (x : ↥M)
    (hx : ∃ y : ↥M, p.holds belongs (push y (push x s))) :
    ∃ b : ↥M, eligible p s x b := by
  obtain ⟨y,hy⟩ := hx
  have ht := h.chk.toGroundBase.singleton y.property
  obtain ⟨hv,H⟩ := recognized h ht
  have mem : y.val ∈ level M ({y.val} : ZFSet) := by
    unfold level
    exact mem_sep.mpr ⟨y.property,rank_lt_of_mem (mem_singleton.mpr rfl)⟩
  exact ⟨⟨_,hv⟩,⟨⟨_,ht⟩,H⟩,y,mem,hy⟩

theorem minimize (p : Formula) (s : Env M) (x : ↥M) : ∃! y : ↥M, minimal p s x y := by
  have ex : ∃ y : ↥M, minimal p s x y := by
    by_cases he : ∃ b : ↥M, eligible p s x b
    · let T : Set (↥M) := {a | ∃ y : ↥M, Level M a.val y.val ∧ eligible p s x y}
      have ht : T.Nonempty := by
        obtain ⟨b,H⟩ := he
        obtain ⟨a,ha⟩ := H.1
        exact ⟨a,b,ha,H⟩
      have wf := InvImage.wf (fun a : ↥M => a.val.rank) wellFounded_lt
      let a := wf.min T ht
      obtain ⟨y,hy,H⟩ := (show a ∈ T from wf.min_mem _ ht)
      refine ⟨y,.inl ⟨H,fun b hb => ?_⟩⟩
      obtain ⟨c,hc⟩ := hb.1
      have le : a.val.rank ≤ c.val.rank :=
        le_of_not_gt (wf.not_lt_min T (show c ∈ T from ⟨b,hc,hb⟩))
      rw [unique h hy,unique h hc]
      intro z hz
      have K := mem_sep.mp hz
      exact mem_sep.mpr ⟨K.1,lt_of_lt_of_le K.2 le⟩
    · exact ⟨⟨_,h.empty⟩,.inr ⟨he,fun _ hx => (notMem_empty _ hx).elim⟩⟩
  obtain ⟨y,hy⟩ := ex
  refine ⟨y,hy,?_⟩
  intro z hz
  apply Subtype.ext
  apply ZFSet.ext
  intro t
  rcases hz with ⟨hz,hz'⟩|⟨hz,hz'⟩ <;> rcases hy with ⟨hy,hy'⟩|⟨hy,hy'⟩
  · exact ⟨hz' _ hy t,hy' _ hz t⟩
  · exact (hy ⟨_,hz⟩).elim
  · exact (hz ⟨_,hy⟩).elim
  · exact ⟨fun H => (hz' _ H rfl).elim,fun H => (hy' _ H rfl).elim⟩

theorem collection : Forcing.Collection M := by
  intro p s a
  obtain ⟨q,hq⟩ := minimalD h p
  have eq (x y : ↥M) :
      q.holds belongs (push y (push x s)) ↔ minimal p s x y := hq _
  obtain ⟨b,hb⟩ := h.replace q s a (by
    intro x _
    obtain ⟨y,hy,H⟩ := minimize h p s x
    exact ⟨y,(eq _ _).mpr hy,fun z hz => H z ((eq _ _).mp hz)⟩)
  refine ⟨⟨_,h.union b.property⟩,?_⟩
  intro x hx H
  obtain ⟨y,hy,_⟩ := minimize h p s x
  have hm := (hb y).mpr ⟨x,hx,(eq _ _).mpr hy⟩
  rcases hy with ⟨⟨_,z,hz,he⟩,_⟩|⟨hn,_⟩
  · exact ⟨z,mem_sUnion.mpr ⟨_,hm,hz⟩,he⟩
  · exact (hn (bounded h p s x H)).elim

end Levels

theorem Ground.replacement_extension (h : Ground M) (P : InternalForcing M)
    {G : Set P.Conditions} (hg : Generic P G) : Forcing.Replacement (extension P G) :=
  Forcing.replacement h P (Levels.collection h) hg

end IU1084
end

/- CodeTruth1084.lean -/
/-! Absolute truth of the actual raw Borel codes, including all inputs that
are internal reals of the larger transitive model. Positive certificates
allow both answers at ill-formed inputs. At genuine codes they agree by
induction, with no rank parameter or external code enumeration. -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor)
variable {M V : ZFSet.{0}}

theorem Ground.right (h : Ground M) {x y : ZFSet.{0}} (hp : pair x y ∈ M) : y ∈ M :=
  h.transitive.mem_trans (mem_pair.mpr (Or.inr rfl) : y ∈ ({x,y} : ZFSet))
    (h.transitive.mem_trans (mem_pair.mpr (Or.inr rfl)) hp)

theorem omega_iff (a : ZFSet.{0}) : a ∈ ZFSet.omega ↔ ∃ n, nat n = a := by
  rw [omega_eq_nat_range,mem_range]

namespace Raw
def step (M X O Z I F t b : ZFSet.{0}) :=
  (t ∈ O ∧ (b = I ↔ t ∈ X)) ∨ t ∉ O ∧
    ((∃ u ∈ M, t = pair Z u ∧ ((b = I ∧ pair u Z ∈ F) ∨ (b = Z ∧ pair u I ∈ F))) ∨
      ∃ g ∈ M, t = pair I g ∧
        ((b = I ∧ ∃ n ∈ O, ∃ u ∈ M, pair n u ∈ g ∧ pair u I ∈ F) ∨
         (b = Z ∧ ∀ n ∈ O, ∃ u ∈ M, pair n u ∈ g ∧ pair u Z ∈ F)))

def post (M X O Z I B F : ZFSet.{0}) :=
  ∀ e ∈ F, e ∈ B ∧ ∃ t ∈ M, ∃ b ∈ M, e = pair t b ∧ step M X O Z I F t b

def cert (M X O Z I B e : ZFSet.{0}) := ∃ F ∈ M, e ∈ F ∧ post M X O Z I B F

theorem mono {X O Z I t b F J : ZFSet.{0}} (ss : F ⊆ J)
    (h : step M X O Z I F t b) : step M X O Z I J t b := by
  rcases h with h|⟨a,⟨u,hu,he,hb⟩|⟨g,hg,he,hb⟩⟩
  · exact Or.inl h
  · refine .inr ⟨a,.inl ⟨_,hu,he,?_⟩⟩
    exact hb.imp (And.imp_right (fun h => ss h)) (And.imp_right (fun h => ss h))
  · refine .inr ⟨a,.inr ⟨_,hg,he,?_⟩⟩
    rcases hb with ⟨hb,n,hn,u,hu,ha,hf⟩|⟨hb,H⟩
    · exact .inl ⟨hb,n,hn,u,hu,ha,ss hf⟩
    · refine .inr ⟨hb,fun n hn => ?_⟩
      obtain ⟨u,hu,ha,hf⟩ := H n hn
      exact ⟨_,hu,ha,ss hf⟩

set_option maxHeartbeats 1000000

theorem fixed (h : Ground M) {X B : ZFSet.{0}} (hx : X ∈ M) (hb : B ∈ M) :
    ∃ J ∈ M, ∀ t ∈ M, ∀ b ∈ M, pair t b ∈ B →
      (pair t b ∈ J ↔ step M X ZFSet.omega (nat 0) (nat 1) J t b) := by
  let J := B.sep (cert M X ZFSet.omega (nat 0) (nat 1) B)
  have hj : J ∈ M := by
    apply h.cut hb (Q := fun s => cert M (s 1).val (s 2).val (s 3).val (s 4).val
      (s 5).val (s 0).val)
      (push ⟨X,hx⟩ (push ⟨_,h.infinity⟩ (push ⟨_,h.num 0⟩
        (push ⟨_,h.num 1⟩ (fun _ => ⟨B,hb⟩)))))
    · unfold cert post step
      first_order h
    · exact fun _ => Iff.rfl
  have good : post M X ZFSet.omega (nat 0) (nat 1) B J := by
    intro e he
    obtain ⟨hB,F,hF,hf,hp⟩ := mem_sep.mp he
    obtain ⟨_,t,ht,b,hb',eq,H⟩ := hp e hf
    exact ⟨hB,_,ht,_,hb',eq,mono (F := F)
      (fun z hz => mem_sep.mpr ⟨(hp z hz).1,F,hF,hz,hp⟩) H⟩
  refine ⟨_,hj,fun t ht b hbm hB => ?_⟩
  constructor
  · intro he
    obtain ⟨_,u,_,v,_,he',H⟩ := good _ he
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he'
    exact H
  · intro H
    have sub : J ⊆ insert (pair t b) J := fun _ => mem_insert_of_mem _
    refine mem_sep.mpr ⟨hB,_,h.insertMem (h.chk.toGroundBase.pair ht hbm) hj,
      mem_insert _ _,?_⟩
    intro e he
    rcases mem_insert_iff.mp he with rfl|he
    · exact ⟨hB,t,ht,b,hbm,rfl,mono sub H⟩
    obtain ⟨hB',u,hu,v,hv,he',H'⟩ := good _ he
    exact ⟨hB',u,hu,v,hv,he',mono sub H'⟩

def decodes (A J : ZFSet.{0}) (x : Cantor) :=
  ∀ c : Code, c.raw ∈ A →
    (pair c.raw (nat 1) ∈ J ↔ x ∈ c.denote) ∧
    (pair c.raw (nat 0) ∈ J ↔ x ∉ c.denote)

theorem table (h : Ground M) {x : Cantor} (hx : real x ∈ M)
    {A : ZFSet.{0}} (ha : A ∈ M) (ht : A.IsTransitive) :
    ∃ J ∈ M, decodes A J x := by
  obtain ⟨J,hj,H⟩ := fixed h hx
    (h.chk.toGroundBase.prod ha (h.upair (h.num 0) (h.num 1)))
  have H1 {t} (ht' : t ∈ A) := H _ (h.transitive.mem_trans ht' ha) _ (h.num 1)
    (pair_mem_prod.mpr ⟨ht',mem_pair.mpr (.inr rfl)⟩)
  have H0 {t} (ht' : t ∈ A) := H _ (h.transitive.mem_trans ht' ha) _ (h.num 0)
    (pair_mem_prod.mpr ⟨ht',mem_pair.mpr (.inl rfl)⟩)
  have h01 : nat 0 ≠ nat 1 := fun e => Nat.zero_ne_one (nat_injective e)
  have right {t u} (hp : pair t u ∈ A) : u ∈ A :=
    ht.mem_trans (mem_pair.mpr (Or.inr rfl) : u ∈ ({t,u} : ZFSet))
      (ht.mem_trans (mem_pair.mpr (Or.inr rfl)) hp)
  refine ⟨J,hj,?_⟩
  intro c hc
  rw [H1 hc,H0 hc]
  induction c with
  | bit n => simp [Code.raw,Code.denote,step,nat_omega,mem_real,h01]
  | neg c ih =>
    have hn : (Code.neg c).raw ∉ ZFSet.omega := by
      intro he
      obtain ⟨n,hn⟩ := (omega_iff _).mp he
      have : Code.bit n = c.neg := Code.raw_injective hn
      contradiction
    have hc' := right (show pair (nat 0) c.raw ∈ A from hc)
    have hh : (pair c.raw (nat 1) ∈ J ↔ x ∈ c.denote) ∧
        (pair c.raw (nat 0) ∈ J ↔ x ∉ c.denote) :=
      ⟨(H1 hc').trans (ih hc').1,(H0 hc').trans (ih hc').2⟩
    rw [Code.raw] at hn
    simp [step,Code.raw,Code.denote,hn,pair_inj,h01,h01.symm,hh.1,hh.2,
      h.transitive.mem_trans hc' ha]
  | join f ih =>
    have hn : (Code.join f).raw ∉ ZFSet.omega := by
      intro he
      obtain ⟨n,hn⟩ := (omega_iff _).mp he
      have : Code.bit n = Code.join f := Code.raw_injective hn
      contradiction
    let g := graph fun n => (f n).raw
    have hg : g ∈ A := right (show pair (nat 1) g ∈ A from hc)
    have hf (n) : (f n).raw ∈ A := right (ht.mem_trans ((mem_graph _ n _).mpr rfl) hg)
    have row (n : ℕ) (v : ZFSet.{0}) :
        (∃ u ∈ M, pair (nat n) u ∈ g ∧ pair u v ∈ J) ↔ pair (f n).raw v ∈ J := by
      simp [g,mem_graph,h.transitive.mem_trans (hf n) ha]
    have pos (n) := (H1 (hf n)).trans (ih n (hf n)).1
    have neg (n) := (H0 (hf n)).trans (ih n (hf n)).2
    rw [Code.raw] at hn
    change pair (nat 1) g ∉ ZFSet.omega at hn
    simp [step,Code.raw,Code.denote,show (graph fun n => (f n).raw) = g from rfl,
      hn,pair_inj,h01,h01.symm,h.transitive.mem_trans hg ha,omega_iff,row,pos,neg]

end Raw
end IU1084
end

/- Generation1084.lean -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor)
variable {M V : ZFSet.{0}} {x : Cantor}

theorem Ground.genericSet (h : Ground M) (S : RandomModel V) (hV : V ⊆ M)
    (hx : real x ∈ M) : filterSet S.P (S.G x) ∈ M := by
  obtain ⟨A,hA,hc,ht⟩ := transitiveCover h.auxForcing h.chk (hV S.P.carrier_mem)
  obtain ⟨J,hj,H⟩ := Raw.table h hx hA ht
  let P := fun p : ZFSet.{0} => pair p (nat 1) ∈ J
  have hcut : S.P.carrier.sep P ∈ M := by
    apply h.cut (hV S.P.carrier_mem) (Q := fun s => pair (s 0).val (s 1).val ∈ (s 2).val)
      (push ⟨_,h.num 1⟩ (fun _ => ⟨_,hj⟩))
    · first_order h
    · exact fun _ => Iff.rfl
  suffices filterSet S.P (S.G x) = S.P.carrier.sep P by rwa [this]
  apply ZFSet.ext
  intro p
  rw [mem_sep]
  have code (q : S.P.Conditions) : P q.val ↔ q ∈ S.G x := by
    have hr := H (S.rep q) (by rw [S.raw]; exact ht _ hc _ q.property)
    unfold P
    rw [← S.raw q]
    exact hr.1
  constructor
  · intro hp
    obtain ⟨q,rfl⟩ := mem_range.mp hp
    exact ⟨q.val.property,(code q.val).mpr q.property⟩
  · rintro ⟨hp,H'⟩
    exact (mem_filterSet _ _ ⟨p,hp⟩).mpr ((code _).mp H')

theorem Ground.contains (h : Ground M) (S : RandomModel V) (hV : V ⊆ M)
    (hx : real x ∈ M) : S.ext x ⊆ M :=
  Value.extension_subset _ _ h (h.genericSet S hV hx) hV

theorem Ground.buildReal (h : Ground M) (x : Cantor) {Q : Env M → Prop} (s : Env M)
    (hd : D Q) (he : ∀ n, Q (push ⟨nat n,h.num n⟩ s) ↔ x n = true) :
    real x ∈ M := by
  obtain ⟨a,ha,H⟩ := h.separate h.infinity (P := fun t => ∃ p : t ∈ M, Q (push ⟨t,p⟩ s))
    s hd (fun t => ⟨fun ht => ⟨t.property,ht⟩, fun ⟨_,ht⟩ => ht⟩)
  suffices a = real x by rwa [← this]
  refine ZFSet.ext fun t => ?_
  constructor
  · intro ht
    obtain ⟨hn,p,hq⟩ := (H t (h.transitive.mem_trans ht ha)).mp ht
    obtain ⟨n,rfl⟩ := (omega_iff _).mp hn
    exact (mem_real _ _).mpr ((he _).mp hq)
  · intro ht
    obtain ⟨n,rfl⟩ := mem_range.mp ht
    exact (H _ (h.num _)).mpr ⟨nat_omega _,h.num _,(he _).mpr n.property⟩

theorem Ground.evaluate (h : Ground M) (c : ℕ → Code) (hc : graph (fun i => (c i).raw) ∈ M)
    (hx : real x ∈ M) : real (IU1082.evaluate c x) ∈ M := by
  obtain ⟨A,hA,hg,ht⟩ := transitiveCover h.auxForcing h.chk hc
  obtain ⟨J,hj,H⟩ := Raw.table h hx hA ht
  apply h.buildReal _ (Q := fun s => ∃ t ∈ M, pair (s 0).val t ∈ (s 1).val ∧
    pair t (s 2).val ∈ (s 3).val)
    (push ⟨_,hc⟩ (push ⟨_,h.num 1⟩ (fun _ => ⟨_,hj⟩)))
  · first_order h
  · intro n
    have ha : (c n).raw ∈ A := by
      have hp := ht _ hg _ ((mem_graph (fun i => (c i).raw) n _).mpr rfl)
      exact ht _ (ht _ hp _ (mem_pair.mpr (Or.inr rfl))) _ (mem_pair.mpr (Or.inr rfl))
    simp [push,mem_graph,h.transitive.mem_trans ha hA,(H _ ha).1,IU1082.evaluate]

theorem Ground.xor (h : Ground M) {d r : Cantor} (hd : real d ∈ M) (hr : real r ∈ M) :
    real (fun n => Bool.xor (d n) (r n)) ∈ M := by
  apply h.buildReal _ (Q := fun s => ¬ ((s 0).val ∈ (s 1).val ↔ (s 0).val ∈ (s 2).val))
    (push ⟨_,hd⟩ (fun _ => ⟨_,hr⟩))
  · first_order h
  · intro n
    simp only [push,mem_real]
    cases d n <;> cases r n <;> decide

theorem Ground.zeroReal (h : Ground M) : real (fun _ => false) ∈ M := by
  apply h.buildReal _ (Q := fun s => ¬ (s 0).val = (s 0).val) (fun _ => ⟨_,h.empty⟩)
  · first_order h
  · intro n
    simp

end IU1084
end

/- Interleave1084.lean -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor)
variable {M V W : ZFSet.{0}} {d z : Cantor}

def DoubleGraph (M O Z F : ZFSet.{0}) :=
  ∀ e ∈ F, ∃ i ∈ O, ∃ v ∈ O, e = pair i v ∧
    ((i = Z ∧ v = Z) ∨ ∃ j ∈ O, ∃ w ∈ O, ∃ u ∈ O,
      NextSet M j i ∧ NextSet M w u ∧ NextSet M u v ∧ pair j w ∈ F)

theorem next_num (h : Ground M) (i j : ℕ) :
    NextSet M (nat i) (nat j) ↔ j = i+1 := by
  rw [next_iff h (h.num _) (h.num _),← nat_succ,nat_injective.eq_iff]

theorem double_entry (h : Ground M) {F : ZFSet.{0}} (hf : DoubleGraph M ZFSet.omega (nat 0) F)
    (n : ℕ) (v : ZFSet.{0}) (hp : pair (nat n) v ∈ F) : v = nat (2*n) := by
  induction n generalizing v with
  | _ =>
    obtain ⟨i,_,b,hb,e,H⟩ := hf _ hp
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨m,rfl⟩ := (omega_iff _).mp hb
    rcases H with ⟨hi,hv⟩|⟨j,hj,w,hw,u,hu,hji,hwu,huv,H⟩
    · simp only [nat_injective.eq_iff] at hi hv
      apply congrArg nat
      omega
    · obtain ⟨j,rfl⟩ := (omega_iff _).mp hj
      obtain ⟨w,rfl⟩ := (omega_iff _).mp hw
      obtain ⟨u,rfl⟩ := (omega_iff _).mp hu
      rw [next_num h] at hji hwu huv
      first
      | omega
      | rename_i n ih _
        have eq : j = n := by omega
        subst j
        have hw' := nat_injective (ih _ H)
        apply congrArg nat
        omega

theorem double_exists (h : Ground M) (n : ℕ) :
    ∃ F ∈ M, DoubleGraph M ZFSet.omega (nat 0) F ∧ pair (nat n) (nat (2*n)) ∈ F := by
  induction n with
  | zero =>
    refine ⟨_,h.chk.toGroundBase.singleton (h.chk.toGroundBase.pair (h.num 0) (h.num 0)),
      ?_,mem_singleton.mpr rfl⟩
    intro e he
    exact ⟨_,nat_omega _,_,nat_omega _,mem_singleton.mp he,.inl ⟨rfl,rfl⟩⟩
  | succ n ih =>
    obtain ⟨F,hF,hf,hp⟩ := ih
    refine ⟨_,h.insertMem (h.chk.toGroundBase.pair (h.num (n+1)) (h.num (2*(n+1)))) hF,
      ?_,mem_insert _ _⟩
    intro e he
    rcases mem_insert_iff.mp he with rfl|he
    · exact ⟨_,nat_omega _,_,nat_omega _,rfl,.inr ⟨_,nat_omega n,_,nat_omega (2*n),
        _,nat_omega (2*n+1),(next_num h _ _).mpr rfl,(next_num h _ _).mpr rfl,
        (next_num h _ _).mpr (by omega),mem_insert_of_mem _ hp⟩⟩
    obtain ⟨i,hi,v,hv,e',H⟩ := hf _ he
    refine ⟨_,hi,_,hv,e',H.imp_right ?_⟩
    rintro ⟨j,hj,w,hw,u,hu,H₁,H₂,H₃,H₄⟩
    exact ⟨_,hj,_,hw,_,hu,H₁,H₂,H₃,mem_insert_of_mem _ H₄⟩

theorem Ground.double (h : Ground M) : graph (fun n => nat (2*n)) ∈ M := by
  obtain ⟨F,hF,H⟩ := h.replacement
    (P := fun i e => ∃ J ∈ M, DoubleGraph M ZFSet.omega (nat 0) J ∧
      ∃ w ∈ M, pair i w ∈ J ∧ e = pair i w)
    (Q := fun s => ∃ J ∈ M, DoubleGraph M (s 2).val (s 3).val J ∧
      ∃ w ∈ M, pair (s 1).val w ∈ J ∧ (s 0).val = pair (s 1).val w)
    (push ⟨_,h.infinity⟩ (fun _ => ⟨_,h.num 0⟩))
    (by unfold DoubleGraph NextSet; first_order h) (fun _ _ => Iff.rfl) _ h.infinity (by
      intro i hi
      obtain ⟨n,rfl⟩ := (omega_iff _).mp hi
      obtain ⟨J,hJ,H,hp⟩ := double_exists h n
      refine ⟨_,h.chk.toGroundBase.pair (h.num n) (h.num (2*n)),
        ⟨J,hJ,H,_,h.num _,hp,rfl⟩,?_⟩
      rintro _ _ ⟨K,_,hK,w,_,hw,rfl⟩
      rw [double_entry h hK _ _ hw])
  suffices F = graph (fun n => nat (2*n)) by rwa [← this]
  apply ZFSet.ext
  intro e
  constructor
  · intro he
    obtain ⟨i,hi,J,_,hJ,w,_,hw,rfl⟩ := (H _ (h.transitive.mem_trans he hF)).mp he
    obtain ⟨n,rfl⟩ := (omega_iff _).mp hi
    exact (mem_graph _ _ _).mpr (double_entry h hJ _ _ hw).symm
  · intro he
    obtain ⟨n,rfl⟩ := mem_range.mp he
    obtain ⟨J,hJ,hj,hp⟩ := double_exists h n
    exact (H _ (h.chk.toGroundBase.pair (h.num _) (h.num _))).mpr
      ⟨_,nat_omega n,J,hJ,hj,_,h.num _,hp,rfl⟩

theorem weave_even (d z : Cantor) (n : ℕ) : weave d z (2*n) = d n := by
  simp [weave]
theorem weave_odd (d z : Cantor) (n : ℕ) : weave d z (2*n+1) = z n := by
  unfold weave
  rw [ite_eq_right (by omega),show (2*n+1)/2 = n by omega]

theorem continuous_weave (d : Cantor) : Continuous (weave d) := by
  apply continuous_pi
  intro n
  by_cases h : n % 2 = 0
  · simp only [weave,h,ite_true]
    exact continuous_const
  · simp only [weave,h,ite_false]
    exact continuous_apply _

theorem Ground.unweave (h : Ground M) (hw : real (weave d z) ∈ M) :
    real d ∈ M ∧ real z ∈ M := by
  constructor
  · apply h.buildReal _ (Q := fun s => ∃ t ∈ (s 1).val, pair (s 0).val t ∈ (s 2).val)
      (push ⟨_,hw⟩ (fun _ => ⟨_,h.double⟩))
    · first_order h
    · intro n
      simp [push,mem_graph,mem_real,weave_even]
  · apply h.buildReal _ (Q := fun s => ∃ t ∈ (s 1).val, ∃ w ∈ M,
      pair (s 0).val w ∈ (s 2).val ∧ NextSet M w t)
      (push ⟨_,hw⟩ (fun _ => ⟨_,h.double⟩))
    · unfold NextSet
      first_order h
    · intro n
      simp only [push,mem_graph]
      constructor
      · rintro ⟨t,ht,_,_,rfl,H⟩
        rw [(next_iff h (h.num _) (h.transitive.mem_trans ht hw)).mp H,← nat_succ,mem_real,
          weave_odd] at ht
        exact ht
      · intro hz
        exact ⟨_,(mem_real _ (2*n+1)).mpr (by rwa [weave_odd]),_,h.num _,rfl,
          (next_num h _ _).mpr rfl⟩

theorem Ground.weave_mem (h : Ground M) (hd : real d ∈ M) (hz : real z ∈ M) :
    real (weave d z) ∈ M := by
  apply h.buildReal _ (Q := fun s => (∃ i ∈ (s 1).val, pair i (s 0).val ∈ (s 3).val) ∨
    ∃ i ∈ (s 2).val, ∃ w ∈ M, pair i w ∈ (s 3).val ∧ NextSet M w (s 0).val)
    (push ⟨_,hd⟩ (push ⟨_,hz⟩ (fun _ => ⟨_,h.double⟩)))
  · unfold NextSet
    first_order h
  · intro n
    simp only [push]
    constructor
    · rintro (⟨i,hi,H⟩|⟨i,hi,w,_,H,H'⟩)
      · obtain ⟨i,rfl⟩ := mem_range.mp hi
        rw [← nat_injective ((mem_graph (fun k => nat (2*k)) i.val (nat n)).mp H),weave_even]
        exact i.property
      · obtain ⟨i,rfl⟩ := mem_range.mp hi
        obtain rfl := (mem_graph _ _ _).mp H
        rw [(next_num h _ _).mp H',weave_odd]
        exact i.property
    · intro hw
      rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with he|he
      · rw [he,weave_even] at hw
        exact .inl ⟨_,(mem_real _ _).mpr hw,(mem_graph _ _ _).mpr (congrArg nat he.symm)⟩
      · rw [he,weave_odd] at hw
        exact .inr ⟨_,(mem_real _ _).mpr hw,_,h.num _,(mem_graph _ _ _).mpr rfl,
          (next_num h _ _).mpr he⟩

end IU1084
end

/- Stage1084.lean -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor)
variable {M V W : ZFSet.{0}}

namespace Ground
variable (h : Ground M)
include h

theorem formGraph (s : ℕ → ZFSet.{0}) {P : ZFSet.{0} → ZFSet.{0} → Prop}
    (hr : CheckFormula.Replace M P) (hm : ∀ n, s n ∈ M)
    (he : ∀ n y, y ∈ M → (P (nat n) y ↔ y = pair (nat n) (s n))) :
    graph s ∈ M := by
  have hp (n) := h.chk.toGroundBase.pair (h.num n) (hm n)
  obtain ⟨F,hF,H⟩ := hr _ h.infinity (by
    intro x hx
    obtain ⟨n,rfl⟩ := (omega_iff _).mp hx
    exact ⟨_,hp n,(he _ _ (hp n)).mpr rfl,fun _ hy => (he _ _ hy).mp⟩)
  suffices F = graph s by rwa [← this]
  apply ZFSet.ext
  intro y
  constructor
  · intro hy
    have hy' := h.transitive.mem_trans hy hF
    obtain ⟨x,hx,hp'⟩ := (H _ hy').mp hy
    obtain ⟨n,rfl⟩ := (omega_iff _).mp hx
    exact mem_range.mpr ⟨n,((he n y hy').mp hp').symm⟩
  · intro hy
    obtain ⟨n,rfl⟩ := mem_range.mp hy
    exact (H _ (hp n)).mpr ⟨_,nat_omega n,(he n _ (hp n)).mpr rfl⟩

theorem identity : graph nat ∈ M := by
  apply h.formGraph _ (P := fun i y => y = pair i i) _ h.num (fun _ _ _ => Iff.rfl)
  apply h.replacement (Q := fun s => (s 0).val = pair (s 1).val (s 1).val)
    (fun _ => ⟨_,h.empty⟩)
  · first_order h
  · exact fun _ _ => Iff.rfl

theorem step {a b : ZFSet.{0}} (ha : a ∈ M) (hb : b ∈ M) :
    graph (fun n => if n = 0 then a else b) ∈ M := by
  apply h.formGraph _ (P := fun i y => (i = nat 0 ∧ y = pair i a) ∨
    (¬ i = nat 0 ∧ y = pair i b))
  · apply h.replacement (Q := fun s =>
      ((s 1).val = (s 2).val ∧ (s 0).val = pair (s 1).val (s 3).val) ∨
      (¬ (s 1).val = (s 2).val ∧ (s 0).val = pair (s 1).val (s 4).val))
      (push ⟨_,h.num 0⟩ (push ⟨_,ha⟩ (fun _ => ⟨_,hb⟩)))
    · first_order h
    · exact fun _ _ => Iff.rfl
  · intro n
    split <;> assumption
  · intro n y _
    by_cases hn : n = 0 <;> simp [nat_injective.eq_iff,hn]

theorem tag {a : ZFSet.{0}} {s : ℕ → ZFSet.{0}} (ha : a ∈ M) (hs : graph s ∈ M) :
    graph (fun n => pair a (s n)) ∈ M := by
  have hm (n) := h.right (h.transitive.mem_trans ((mem_graph s n _).mpr rfl) hs)
  apply h.formGraph _ (P := fun i y => ∃ u ∈ M, pair i u ∈ graph s ∧ y = pair i (pair a u))
  · apply h.replacement (Q := fun s => ∃ u ∈ M, pair (s 1).val u ∈ (s 2).val ∧
      (s 0).val = pair (s 1).val (pair (s 3).val u))
      (push ⟨_,hs⟩ (fun _ => ⟨_,ha⟩))
    · first_order h
    · exact fun _ _ => Iff.rfl
  · exact fun n => h.chk.toGroundBase.pair ha (hm n)
  · intro n y _
    simp [mem_graph,hm]

theorem restrict : RandomRaw.Restrict M := by
  intro C hC F hF S hS
  let P (z : ZFSet.{0}) := ∃ i ∈ ZFSet.omega, ∃ w ∈ M, pair i w ∈ F ∧
    ∃ p ∈ C, pair i p ∈ S ∧ z = pair w p
  have hb := h.chk.toGroundBase.prod (h.union (h.union hF)) hC
  have ht : (prod (sUnion (sUnion F)) C).sep P ∈ M := by
    apply h.cut hb (Q := fun s => ∃ i ∈ (s 1).val, ∃ w ∈ M, pair i w ∈ (s 2).val ∧
      ∃ p ∈ (s 3).val, pair i p ∈ (s 4).val ∧ (s 0).val = pair w p)
      (push ⟨_,h.infinity⟩ (push ⟨_,hF⟩ (push ⟨_,hC⟩ (fun _ => ⟨_,hS⟩))))
    · first_order h
    · exact fun _ => Iff.rfl
  refine ⟨_,ht,fun z _ => mem_sep.trans ⟨And.right,fun hp => ⟨?_,hp⟩⟩⟩
  obtain ⟨_,_,_,_,hw,_,hp,_,rfl⟩ := hp
  exact pair_mem_prod.mpr ⟨right_mem hw,hp⟩

end Ground

/-- Outstanding ground operations in the canonical public stage construction. -/
structure Tables : Prop where
  positive : ∀ {V : ZFSet.{0}}, Ground V → RandomRaw.carrier V ∈ V
  order : ∀ {V : ZFSet.{0}}, Ground V → RandomRaw.order V ∈ V
  labels : ∀ {V : ZFSet.{0}}, Ground V → ∃ L ∈ V, RandomRaw.Labels V L
  pools : ∀ {V : ZFSet.{0}}, Ground V → ∀ C ∈ V, ∀ O ∈ V, ∀ L ∈ V, ∀ D ∈ V, ∀ e ∈ V,
    RandomRaw.pool C O L D e ∈ V
  choice : ∀ {V : ZFSet.{0}}, Ground V → RandomRaw.MatrixChoice V

theorem Ground.fragment (h : Ground M) (t : Tables) : RandomFragment M where
  count := h.count
  transitive := h.transitive
  models := h.models
  positive := t.positive h
  order := t.order h
  labels := t.labels h
  infinity := h.infinity
  identity := h.identity
  step := fun _ ha _ hb => h.step ha hb
  tag := fun _ ha _ hs => h.tag ha hs
  restrict := h.restrict
  pools := t.pools h
  choice := t.choice h

def Ground.stage (h : Ground M) (t : Tables) : RandomModel M := (h.fragment t).stage

/-- Only the extension's first-order ZFC model and its isomorphism.
Countability and transitivity of the extension are proved separately. -/
def Preservation : Prop :=
  ∀ {V : ZFSet.{0}}, Ground V → ∀ (S : RandomModel V) (d : Cantor), d ∈ R V →
    ∃ U : IU16410.ZFCModel.{1}, ∃ e : U.obj ≃ ↥(S.ext d),
      ∀ x y, U.mem x y ↔ (e x).val ∈ (e y).val

theorem Ground.extension (h : Ground V) (pr : Preservation) (S : RandomModel V)
    {d : Cantor} (hd : d ∈ R V) : Ground (S.ext d) :=
  ⟨extension_count S _,ext_transitive _ _,pr h S d hd⟩

def One (t : Tables) (h : Ground M) (A : ZFSet.{0}) :=
  A = M ∨ ∃ x ∈ R M, A = (h.stage t).ext x

namespace One
variable {t : Tables} {h : Ground M} {A : ZFSet.{0}}

theorem ground (a : One t h A) (pr : Preservation) : Ground A := by
  rcases a with rfl|⟨x,hx,rfl⟩
  · exact h
  · exact h.extension pr _ hx

theorem sub (a : One t h A) : M ⊆ A := by
  rcases a with rfl|⟨x,hx,rfl⟩
  · exact fun _ hx => hx
  · exact (h.stage t).ground_subset hx

theorem generator (a : One t h A) : ∃ x : Cantor, real x ∈ A ∧
    ∀ {W : ZFSet.{0}}, Ground W → M ⊆ W → real x ∈ W → A ⊆ W := by
  rcases a with rfl|⟨x,hx,rfl⟩
  · exact ⟨_,h.zeroReal,fun _ hs _ => hs⟩
  · exact ⟨_,(h.stage t).self_mem hx,fun hw hs hy => hw.contains _ hs hy⟩

end One
end IU1084
end

/- Reduction1084.lean -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet MeasureTheory
open InvariantsUniversality.JPCube (Cantor)
variable {M V W : ZFSet.{0}} {d z : Cantor}

def Reduction (S : RandomModel M) (T : RandomModel V) (f : R M → R V) :=
  Measurable f ∧ ∀ x y, S.E x.val y.val ↔ T.E (f x).val (f y).val

theorem red_refl (S : RandomModel M) : Reduction S S id :=
  ⟨measurable_id,fun _ _ => Iff.rfl⟩

theorem Reduction.weak {S : RandomModel M} {T : RandomModel V} (h : Ground M)
    {f : R M → R V} (hf : Reduction S T f) : Weak S T f where
  measurable := hf.1
  fibres := by
    intro y
    by_cases hy : ∃ x, f x = y
    · obtain ⟨x,rfl⟩ := hy
      apply ((S.E_countable h.models x.val).preimage
        (Subtype.val_injective (p := fun z => z ∈ R M))).mono
      intro u hu
      have he : f u = f x := hu
      apply (hf.2 x u).mpr
      rw [he]
      exact T.E_equivalence.refl _
    · exact Set.countable_empty.mono fun u hu => (hy ⟨u,hu⟩).elim
  hom := fun x y => (hf.2 x y).mp

theorem weak_comp {S : RandomModel M} {T : RandomModel V} {U : RandomModel W}
    {f : R M → R V} {g : R V → R W} (hf : Weak S T f) (hg : Weak T U g) :
    Weak S U (g ∘ f) where
  measurable := hg.measurable.comp hf.measurable
  hom := fun _ _ h => hg.hom _ _ (hf.hom _ _ h)
  fibres := by
    intro w
    apply ((hg.fibres w).biUnion (fun y _ => hf.fibres y)).mono
    intro x hx
    exact Set.mem_iUnion.mpr ⟨f x,Set.mem_iUnion.mpr ⟨hx,rfl⟩⟩

theorem generated_weave (pr : Preservation) (cover : UpdatedNullSections) (h : Ground M)
    (S : RandomModel M) (T : RandomModel (S.ext d)) (hd : d ∈ R M) (hz : z ∈ R (S.ext d)) :
    S.ext (weave d z) = T.ext z := by
  have hw := weave_random cover h S hd hz
  have hy := h.extension pr S hw
  have hb := h.extension pr S hd
  have hu := hb.extension pr T hz
  obtain ⟨a,b⟩ := hy.unweave (S.self_mem hw)
  apply ZFSet.ext
  intro x
  exact ⟨fun hx => hu.contains S (fun _ hm => T.ground_subset hz (S.ground_subset hd hm))
    (hu.weave_mem (T.ground_subset hz (S.self_mem hd)) (T.self_mem hz)) hx,
    fun hx => hy.contains T (hy.contains S (S.ground_subset hw) a) b hx⟩

def interleave (cover : UpdatedNullSections) (h : Ground M) (S : RandomModel M)
    (hd : d ∈ R M) (z : R (S.ext d)) : R M :=
  ⟨weave d z.val,weave_random cover h S hd z.property⟩

theorem interleave_reduces (pr : Preservation) (cover : UpdatedNullSections) (h : Ground M)
    (S : RandomModel M) (T : RandomModel (S.ext d)) (hd : d ∈ R M) :
    Reduction T S (interleave cover h S hd) := by
  constructor
  · exact ((continuous_weave d).measurable.comp measurable_subtype_coe).subtype_mk
  · intro x y
    have hx := weave_random cover h S hd x.property
    have hy := weave_random cover h S hd y.property
    change (_ ∧ _ ∧ _) ↔ weave d x.val ∈ R M ∧ weave d y.val ∈ R M ∧
      S.ext (weave d x.val) = S.ext (weave d y.val)
    rw [generated_weave pr cover h S T hd x.property, generated_weave pr cover h S T hd y.property]
    exact ⟨fun H => ⟨hx,hy,H.2.2⟩,fun H => ⟨x.property,y.property,H.2.2⟩⟩

variable {t : Tables} {h : Ground M}

theorem One.iterate (pr : Preservation) (cover : UpdatedNullSections)
    (a : One t h V) (S : RandomModel V) (hx : z ∈ R V) : One t h (S.ext z) := by
  rcases a with rfl|⟨d,hd,rfl⟩
  · exact Or.inr ⟨z,hx,congrArg (fun s : RandomModel _ => s.ext z) (S.unique _)⟩
  · exact Or.inr ⟨_,weave_random cover h _ hd hx,(generated_weave pr cover h _ S hd hx).symm⟩

theorem One.reduction (pr : Preservation) (cover : UpdatedNullSections)
    (a : One t h V) (S : RandomModel V) (T : RandomModel M) :
    ∃ f : R V → R M, Reduction S T f := by
  rcases a with rfl|⟨d,hd,rfl⟩
  · rw [S.unique T]
    exact ⟨_,red_refl T⟩
  · rw [T.unique (h.stage t)]
    exact ⟨_,interleave_reduces pr cover h _ S hd⟩

end IU1084
end

/- Factor1084.lean -/
/-! Distribution and disintegration interfaces, stated on actual Borel codes.
No interface asserts equality, nesting or randomness of extensions.
The zero-section operation is for the conditional distribution of the
original input over a readout, not the independent two-coordinate product. -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped ENNReal Classical
variable {M V A W : ZFSet.{0}} {x y : Cantor}

def Coded (V : ZFSet.{0}) (c : ℕ → Code) := graph (fun i => (c i).raw) ∈ V
def Reads (V : ZFSet.{0}) (x y : Cantor) :=
  ∃ c : ℕ → Code, Coded V c ∧ evaluate c x = y

theorem Reads.mem (h : Reads V x y) (hw : Ground W) (hs : V ⊆ W) (hx : real x ∈ W) :
    real y ∈ W := by
  obtain ⟨c,hc,rfl⟩ := h
  exact hw.evaluate _ (hs hc) hx

/-- Reconstruct a bit code of a particular real using the actual Boolean
values in the given forcing and the actual name selected by valuation. -/
theorem from_bits (h : Ground V) (S : RandomModel V) (hx : x ∈ R V)
    (hy : real y ∈ S.ext x) : Reads V x y := by
  obtain ⟨τ,hτ,_,he⟩ := (mem_extension _ _ _).mp hy
  obtain ⟨c,hc,_,H⟩ := S.boolean_values h.models hτ
  refine ⟨c,hc,funext fun n => Bool.eq_iff_iff.mpr ?_⟩
  rw [(H n).2.2 _ hx,← he,mem_real]

def pullbacks : Prop :=
  ∀ {V : ZFSet.{0}}, Ground V → ∀ c, Coded V c → ∀ a : Code, a.raw ∈ V →
    ∃ b : Code, b.raw ∈ V ∧ b.denote = evaluate c ⁻¹' a.denote

def Avoids (V : ZFSet.{0}) (μ : Measure Cantor) (x : Cantor) :=
  ∀ a : Code, a.raw ∈ V → μ a.denote = 0 → x ∉ a.denote

def law (c : ℕ → Code) : Measure Cantor := fairHaar.map (evaluate c)

theorem push_avoids (pb : pullbacks) (h : Ground V) {c : ℕ → Code} (hc : Coded V c)
    (hx : x ∈ R V) : Avoids V (law c) (evaluate c x) := by
  intro a ha hz
  obtain ⟨b,hb,he⟩ := pb h _ hc a ha
  rw [law,Measure.map_apply (evaluate_measurable c) a.measurable,← he] at hz
  exact fun hx' => hx b hb hz (he.symm ▸ (show x ∈ evaluate c ⁻¹' a.denote from hx'))

/-- Data still needed from the coded distribution and quantile construction.
The diffuse pushforward need only be absolutely continuous. Its inverse
may fail on a coded null set. The atomic alternative has a distinct role. -/
structure Calibration (V : ZFSet.{0}) (μ : Measure Cantor) : Prop where
  atoms : ∀ x, μ {x} ≠ 0 → real x ∈ V
  diffuse : ∃ a : Code, a.raw ∈ V ∧ a.denote = {x | μ {x} = 0} ∧
    ∃ f g, Coded V f ∧ Coded V g ∧
    ((μ.restrict a.denote).map (evaluate f)).AbsolutelyContinuous fairHaar ∧
    ∃ e : Code, e.raw ∈ V ∧ μ e.denote = 0 ∧
      ∀ x ∈ a.denote, x ∉ e.denote → evaluate g (evaluate f x) = x

theorem calibrate (pb : pullbacks) (h : Ground V) {μ : Measure Cantor}
    (k : Calibration V μ) (hx : Avoids V μ x) (hn : real x ∉ V) :
    ∃ d ∈ R V, Reads V x d ∧ Reads V d x := by
  obtain ⟨a,ha,he,f,g,hf,hg,ac,e,he',hz,inv⟩ := k.diffuse
  have hx' : x ∈ a.denote := by
    rw [he]
    exact by_contra fun H => hn (k.atoms x H)
  refine ⟨_,?_,⟨f,hf,rfl⟩,⟨g,hg,inv _ hx' (hx e he' hz)⟩⟩
  intro b hb h0 H
  obtain ⟨u,hu,hue⟩ := pb h f hf b hb
  have hh := ac h0
  rw [Measure.map_apply (evaluate_measurable f) b.measurable,← hue,
    Measure.restrict_apply u.measurable,← Code.denote_meet] at hh
  have ht := h.step (h.chk.toGroundBase.pair (h.num 0) hu)
    (h.chk.toGroundBase.pair (h.num 0) ha)
  have hm : (u.meet a).raw ∈ V :=
    h.chk.toGroundBase.pair (h.num 0) (h.chk.toGroundBase.pair (h.num 1) ((show graph (fun n => (if n = 0 then u.neg else a.neg).raw) ∈ V by
        simp only [apply_ite Code.raw,Code.raw]; exact ht)))
  apply hx _ hm hh
  rw [Code.denote_meet,hue]
  exact ⟨H,hx'⟩

/-- Conditional kernel for the original random input, given a ground readout c.
A name for a Borel set over the parameter admits a ground representative
on its fibre. The zero-mass locus for each ground code is ground coded. -/
structure Disintegration (V : ZFSet.{0}) (S : RandomModel V) (c : ℕ → Code) where
  K : Cantor → Measure Cantor
  measurable : ∀ U, MeasurableSet U → Measurable (fun y => K y U)
  integral : ∀ a b : Code, fairHaar ((evaluate c ⁻¹' a.denote) ∩ b.denote) =
    ∫⁻ y in a.denote, K y b.denote ∂law c
  zeroTest : ∀ b : Code, b.raw ∈ V → ∃ a : Code, a.raw ∈ V ∧
    ∀ y, y ∈ a.denote ↔ K y b.denote = 0
  fibre : ∀ d ∈ R V, ∀ u : Code, u.raw ∈ S.ext d →
    ∃ b : Code, b.raw ∈ V ∧ K d u.denote = K d b.denote ∧
      ∀ x, evaluate c x = d → (x ∈ u.denote ↔ x ∈ b.denote)

theorem conditional_avoids (pb : pullbacks) (h : Ground V) (S : RandomModel V)
    {c : ℕ → Code} (hc : Coded V c) (D : Disintegration V S c)
    (hx : x ∈ R V) (hy : evaluate c x ∈ R V) :
    Avoids (S.ext (evaluate c x)) (D.K (evaluate c x)) x := by
  intro u hu h0 H
  obtain ⟨b,hb,eq,fib⟩ := D.fibre _ hy u hu
  obtain ⟨a,ha,he⟩ := D.zeroTest b hb
  obtain ⟨w,hw,hw'⟩ := pb h c hc a ha
  have hnull : fairHaar (w.meet b).denote = 0 := by
    rw [Code.denote_meet,hw',D.integral]
    exact (setLIntegral_congr_fun a.measurable (g := fun _ => 0)
      (fun y h' => (he y).mp h')).trans lintegral_zero
  apply hx _ (S.meet_mem hw hb) hnull
  rw [Code.denote_meet,hw']
  exact ⟨(he _).mpr (eq.symm.trans h0),(fib x rfl).mp H⟩

structure DistributionInputs : Prop where
  pb : pullbacks
  push : ∀ {V : ZFSet.{0}}, Ground V → ∀ c, Coded V c → Calibration V (law c)
  conditional : ∀ {V : ZFSet.{0}}, Ground V → ∀ (S : RandomModel V) c, Coded V c →
    ∃ D : Disintegration V S c, ∀ d ∈ R V, Calibration (S.ext d) (D.K d)

theorem factor_below (k : DistributionInputs) (h : Ground V) (S : RandomModel V)
    (hx : x ∈ R V) (hy : real y ∈ S.ext x) (hn : real y ∉ V) :
    ∃ d ∈ R V, Reads V y d ∧ Reads V d y := by
  obtain ⟨c,hc,rfl⟩ := from_bits h S hx hy
  exact calibrate k.pb h (k.push h _ hc) (push_avoids k.pb h hc hx) hn

theorem factor_above (k : DistributionInputs) (pr : Preservation)
    (h : Ground M) (S : RandomModel M) (hx : x ∈ R M) (hy : y ∈ R M)
    (hxy : real y ∈ S.ext x) (hn : real x ∉ S.ext y) :
    ∃ d ∈ R (S.ext y), Reads (S.ext y) x d ∧ Reads (S.ext y) d x := by
  obtain ⟨c,hc,rfl⟩ := from_bits h S hx hxy
  obtain ⟨D,hd⟩ := k.conditional h S _ hc
  exact calibrate k.pb (h.extension pr S hy) (hd _ hy)
    (conditional_avoids k.pb h S hc D hx hy) hn

theorem intermediate (k : DistributionInputs) (pr : Preservation)
    {t : Tables} {h : Ground M} (a : One t h A) (w : One t h W) (sub : A ⊆ W) :
    One t (a.ground pr) W := by
  rcases a with rfl|⟨y,hy,rfl⟩
  · exact w
  let S := h.stage t
  have hg := h.extension pr S hy
  rcases w with rfl|⟨x,hx,rfl⟩
  · exact Or.inl (ZFSet.ext fun _ => ⟨fun h' => S.ground_subset hy h',fun h' => sub h'⟩)
  have hw := h.extension pr S hx
  by_cases hn : real x ∈ S.ext y
  · have inv := hg.contains S (S.ground_subset hy) hn
    exact Or.inl (ZFSet.ext fun _ => ⟨fun h' => inv h',fun h' => sub h'⟩)
  obtain ⟨d,hd,H,K⟩ := factor_above k pr h S hx hy (sub (S.self_mem hy)) hn
  let T := hg.stage t
  have ht := hg.extension pr T hd
  have i := ht.contains S (fun _ hm => T.ground_subset hd (S.ground_subset hy hm))
    (K.mem ht (T.ground_subset hd) (T.self_mem hd))
  have j := hw.contains T sub (H.mem hw sub (S.self_mem hx))
  exact Or.inr ⟨d,hd,ZFSet.ext fun _ => ⟨fun hz => i hz,fun hz => j hz⟩⟩

end IU1084
end

/- Cylinders1084.lean -/
/-! Small cylinders in every cone of the Cohen poset. -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped ENNReal Classical

def cone (s : String₂) : Set Cantor := {x | ∀ i (hi : i < s.length), x i = s[i]}

theorem cone_prefix {s : String₂} {z : Cantor} {n : ℕ}
    (h : endExtends s (headBits z n)) : z ∈ cone s := by
  obtain ⟨u,hu⟩ := h
  have hp : s <+: headBits z n := ⟨u,hu.symm⟩
  intro i hi
  simpa [headBits] using (hp.getElem hi).symm

theorem code_prefix (s t : String₂) : stringCode s ⊆ stringCode t ↔ endExtends s t := by
  constructor
  · intro hs
    have find (i : Fin s.length) : ∃ j : Fin t.length, j.val = i.val ∧ t.get j = s.get i := by
      have hi : pair (nat i.val) (nat (if s.get i then 1 else 0)) ∈ stringCode s :=
        mem_range.mpr ⟨i,rfl⟩
      obtain ⟨j,e⟩ := mem_range.mp (hs hi)
      obtain ⟨h1,h2⟩ := pair_inj.mp e
      refine ⟨j,nat_injective h1,?_⟩
      have he := nat_injective h2
      cases ht : t.get j <;> cases hu : s.get i <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,
        Nat.zero_ne_one,Nat.one_ne_zero]
    have hl : s.length ≤ t.length := by
      by_contra! hn
      obtain ⟨j,e,_⟩ := find ⟨t.length,hn⟩
      exact (Nat.ne_of_lt j.isLt) e
    have hp : s <+: t := by
      apply List.prefix_iff_getElem.mpr
      refine ⟨hl,fun i hi => ?_⟩
      obtain ⟨⟨j,hj⟩,e,H⟩ := find ⟨i,hi⟩
      change j = i at e
      subst j
      exact H.symm
    obtain ⟨u,hu⟩ := hp
    exact ⟨u,hu.symm⟩
  · rintro ⟨u,rfl⟩ e he
    obtain ⟨i,rfl⟩ := mem_range.mp he
    apply mem_range.mpr
    refine ⟨⟨i.val,by simp; omega⟩,?_⟩
    simp [List.get_eq_getElem,List.getElem_append_left i.isLt]

def spur (s : String₂) (m : ℕ) : String₂ :=
  s ++ (List.replicate m false ++ [true])

theorem spur_disjoint (s : String₂) : Pairwise fun i j =>
    Disjoint (cone (spur s i)) (cone (spur s j)) := by
  have H (i j : ℕ) (h : i < j) : Disjoint (cone (spur s i)) (cone (spur s j)) := by
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hi' := hi (s.length+i) (by simp [spur])
    have hj' := hj (s.length+i) (by simp [spur]; omega)
    simp only [spur,List.getElem_append_right (Nat.le_add_right s.length i),
      Nat.add_sub_cancel_left] at hi' hj'
    rw [List.getElem_append_right (by simp)] at hi'
    rw [List.getElem_append_left (by simpa using h)] at hj'
    simp at hi' hj'
    simp [hi'] at hj'
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact H i j h
  · exact (H j i h).symm

theorem small_cone (μ : Measure Cantor) [IsFiniteMeasure μ] (s : String₂)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ t : String₂, endExtends s t ∧ μ (cone t) < ε := by
  have hm (i) : MeasurableSet (cone (spur s i)) := by
    unfold cone
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have h := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
    (μ := μ) (fun i => (hm i).nullMeasurableSet) (spur_disjoint s)
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact ⟨spur s n,⟨_,rfl⟩,lt_of_le_of_lt (measure_mono
    (fun _ hx => Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨le_rfl,hx⟩⟩)) hn⟩

def budget (n i : ℕ) : ℝ≥0∞ := (2⁻¹)^n * 2⁻¹ * (2⁻¹)^i

theorem budget_pos (n i : ℕ) : 0 < budget n i := by
  unfold budget
  have hp : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.mpr (by simp)
  exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne') hp.ne') (pow_ne_zero _ hp.ne'))

theorem small_rows_null (μ : Measure Cantor) (s : ℕ → ℕ → String₂)
    (h : ∀ n i, μ (cone (s n i)) < budget n i) :
    μ (⋂ n, ⋃ i, cone (s n i)) = 0 := by
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := 2⁻¹) (ENNReal.inv_lt_one.mpr (by norm_num)))
  apply Eventually.of_forall
  intro n
  calc
    _ ≤ μ (⋃ i, cone (s n i)) := measure_mono (Set.iInter_subset _ n)
    _ ≤ ∑' i, μ (cone (s n i)) := measure_iUnion_le _
    _ ≤ ∑' i, budget n i := ENNReal.tsum_le_tsum fun i => (h n i).le
    _ = _ := by
      simp only [budget,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,mul_assoc]
      rw [ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp),mul_one]

end IU1084
end

/- NoCohen1084.lean -/
/-! No Cohen real by a sequence of small dense open sets. The only additional
coding input here is a table of numerical cylinder comparisons. -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped ENNReal Classical
variable {M : ZFSet.{0}} {z : Cantor}

/-- The table contains ALL qualifying strings, with their raw cylinder codes.
There is no choice of a dense open set or null set in the interface. -/
def CylinderTables : Prop :=
  ∀ {M : ZFSet.{0}}, Ground M → ∀ c, Coded M c →
    ZFSet.range stringCode ∈ M ∧
    ∃ (e : ℕ → String₂) (C : String₂ → Code), Function.Surjective e ∧
      (∀ s, (C s).denote = cone s) ∧
      ∃ T ∈ M, ∀ n i p, pair (pair (nat n) (nat i)) p ∈ T ↔
        ∃ s, p = pair (stringCode s) (C s).raw ∧ endExtends (e i) s ∧
          law c (cone s) < budget n i

namespace Narrow
variable (h : Ground M)
include h

theorem column {u v : ℕ → ZFSet.{0}} (hrow : graph (fun i => pair (u i) (v i)) ∈ M) :
    graph v ∈ M := by
  have hp (i) := h.right (h.transitive.mem_trans
    ((mem_graph (fun i => pair (u i) (v i)) i _).mpr rfl) hrow)
  apply h.formGraph _ (P := fun i e => ∃ a ∈ M, ∃ b ∈ M,
    pair i (pair a b) ∈ graph (fun j => pair (u j) (v j)) ∧ e = pair i b)
  · apply h.replacement (Q := fun s => ∃ a ∈ M, ∃ b ∈ M,
      pair (s 1).val (pair a b) ∈ (s 2).val ∧ (s 0).val = pair (s 1).val b)
      (fun _ => ⟨_,hrow⟩)
    · first_order h
    · exact fun _ _ => Iff.rfl
  · exact fun i => h.right (hp i)
  · intro n y _
    have hu : u n ∈ M := h.transitive.mem_trans (mem_singleton.mpr rfl)
      (h.transitive.mem_trans (mem_insert _ _) (hp n))
    simp [mem_graph,pair_inj,hu,h.right (hp n)]

def projects (M a b : ZFSet.{0}) := ∀ y ∈ M,
  y ∈ b ↔ ∃ i ∈ M, ∃ x ∈ M, ∃ z ∈ M, pair i (pair x z) ∈ a ∧ y = pair i z

theorem proj_iff {u v : ℕ → ZFSet.{0}} (hr : graph (fun i => pair (u i) (v i)) ∈ M)
    {b} (hb : b ∈ M) :
    projects M (graph (fun i => pair (u i) (v i))) b ↔ b = graph v := by
  have HH (y : ZFSet.{0}) :
      (∃ i ∈ M, ∃ x ∈ M, ∃ z ∈ M, pair i (pair x z) ∈ graph (fun i => pair (u i) (v i)) ∧
        y = pair i z) ↔ y ∈ graph v := by
    constructor
    · rintro ⟨i,_,x,_,z,_,hp,rfl⟩
      obtain ⟨j,he⟩ := mem_range.mp hp
      obtain ⟨rfl,e⟩ := pair_inj.mp he
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact (mem_graph _ _ _).mpr rfl
    · intro hy
      obtain ⟨j,rfl⟩ := mem_range.mp hy
      have hp := (mem_graph (fun i => pair (u i) (v i)) j _).mpr rfl
      have hq := h.right (h.transitive.mem_trans hp hr)
      have hu : u j ∈ M := h.transitive.mem_trans (mem_singleton.mpr rfl)
        (h.transitive.mem_trans (mem_insert _ _) hq)
      exact ⟨_,h.num j,_,hu,_,h.right hq,hp,rfl⟩
  constructor
  · intro H
    refine ZFSet.ext fun y => ?_
    rw [← HH]
    exact ⟨fun hy => (H _ (h.transitive.mem_trans hy hb)).mp hy,fun hy =>
      (H _ (h.transitive.mem_trans ((HH y).mp hy) (column h hr))).mpr hy⟩
  · rintro rfl y _
    exact (HH y).symm

theorem matrix {u v : ℕ → ℕ → ZFSet.{0}}
    (hr : graph (fun n => graph (fun i => pair (u n i) (v n i))) ∈ M) :
    graph (fun n => graph (v n)) ∈ M := by
  have hrow (n) := h.right (h.transitive.mem_trans
    ((mem_graph (fun n => graph (fun i => pair (u n i) (v n i))) n _).mpr rfl) hr)
  apply h.formGraph _ (P := fun i y => ∃ a ∈ M, pair i a ∈
    graph (fun n => graph (fun j => pair (u n j) (v n j))) ∧
    ∃ b ∈ M, projects M a b ∧ y = pair i b)
  · apply h.replacement (Q := fun s => ∃ a ∈ M, pair (s 1).val a ∈ (s 2).val ∧
      ∃ b ∈ M, projects M a b ∧ (s 0).val = pair (s 1).val b)
      (fun _ => ⟨_,hr⟩)
    · unfold projects
      first_order h
    · exact fun _ _ => Iff.rfl
  · exact fun n => column h (hrow n)
  · intro n y _
    constructor
    · rintro ⟨_,_,ha,b,hb,hp,rfl⟩
      obtain rfl := (mem_graph _ _ _).mp ha
      rw [(proj_iff h (hrow n) hb).mp hp]
    · rintro rfl
      exact ⟨_,hrow n,(mem_graph _ _ _).mpr rfl,_,column h (hrow n),
        (proj_iff h (hrow n) (column h (hrow n))).mpr rfl,rfl⟩

def roster (s : ℕ → String₂) : Set String₂ := {t | ∃ i, endExtends (s i) t}

theorem internal {s : ℕ → String₂} {v : ℕ → ZFSet.{0}} (hw : ZFSet.range stringCode ∈ M)
    (hr : graph (fun i => pair (stringCode (s i)) (v i)) ∈ M) :
    rosterCode (roster s) ∈ M := by
  let G := graph fun i => pair (stringCode (s i)) (v i)
  let P (t : ZFSet.{0}) := ∃ i ∈ M, ∃ a ∈ M, ∃ b ∈ M,
    pair i (pair a b) ∈ G ∧ ∀ z ∈ a, z ∈ t
  have hc : (ZFSet.range stringCode).sep P ∈ M := by
    apply h.cut hw (Q := fun s => ∃ i ∈ M, ∃ a ∈ M, ∃ b ∈ M,
      pair i (pair a b) ∈ (s 1).val ∧ ∀ z ∈ a, z ∈ (s 0).val)
      (fun _ => ⟨_,hr⟩)
    · first_order h
    · exact fun _ => Iff.rfl
  suffices rosterCode (roster s) = (ZFSet.range stringCode).sep P by rwa [this]
  refine ZFSet.ext fun z => ?_
  rw [mem_sep]
  constructor
  · intro hz
    obtain ⟨⟨t,i,ht⟩,rfl⟩ := mem_range.mp hz
    have hp := (mem_graph (fun i => pair (stringCode (s i)) (v i)) i _).mpr rfl
    exact ⟨mem_range.mpr ⟨t,rfl⟩,_,h.num i,_,h.transitive.mem_trans
      (mem_range.mpr ⟨s i,rfl⟩) hw,_,h.right (h.right (h.transitive.mem_trans hp hr)),
      hp,fun _ hm => (code_prefix _ _).mpr ht hm⟩
  · rintro ⟨hz,i,_,a,_,b,_,hp,hs⟩
    obtain ⟨t,rfl⟩ := mem_range.mp hz
    obtain ⟨j,he⟩ := mem_range.mp hp
    obtain ⟨_,e⟩ := pair_inj.mp he
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact mem_range.mpr ⟨⟨t,j,(code_prefix _ _).mp hs⟩,rfl⟩

omit h in
theorem dense {s : ℕ → String₂} {e : ℕ → String₂}
    (he : Function.Surjective e) (hs : ∀ i, endExtends (e i) (s i)) :
    denseOpen (roster s) := by
  constructor
  · intro a
    obtain ⟨i,rfl⟩ := he a
    exact ⟨s i,⟨i,[],by simp⟩,hs i⟩
  · rintro t ⟨i,a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨i,a++b,by simp⟩

theorem avoids (t : Tables) (ct : CylinderTables) {c : ℕ → Code} (hc : Coded M c)
    (hz : Avoids M (law c) z) : ¬ CohenOver M z := by
  intro coh
  obtain ⟨hw,e,C,he,hC,T,hT,H⟩ := ct h c hc
  have : IsProbabilityMeasure (law c) :=
    ⟨by rw [law,Measure.map_apply (evaluate_measurable c) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  obtain ⟨u,hu,H'⟩ := t.choice h T hT (by
    intro n i
    obtain ⟨s,hs,hμ⟩ := small_cone (law c) (e i) (budget_pos n i)
    exact ⟨_,(H n i _).mpr ⟨s,rfl,hs,hμ⟩⟩)
  choose s hs using fun n i => (H n i _).mp (H' n i)
  have heq : u = fun n i => pair (stringCode (s n i)) (C (s n i)).raw :=
    funext fun n => funext fun i => (hs n i).1
  subst u
  let f := fun n i => C (s n i)
  let N := Code.neg (Code.join fun n => (Code.join (f n)).neg)
  have hm : N.raw ∈ M := h.chk.toGroundBase.pair (h.num 0)
    (h.chk.toGroundBase.pair (h.num 1) (h.tag (h.num 0) (h.tag (h.num 1) (matrix h hu))))
  have hd : N.denote = ⋂ n, ⋃ i, cone (s n i) := by
    ext x
    simp [N,f,Code.denote,hC]
  apply hz N hm (by rw [hd]; exact small_rows_null _ s (fun n i => (hs n i).2.2))
  rw [hd]
  apply Set.mem_iInter.mpr
  intro n
  have Hn := h.right (h.transitive.mem_trans ((mem_graph
    (fun n => graph (fun i => pair (stringCode (s n i)) (C (s n i)).raw)) n _).mpr rfl) hu)
  obtain ⟨_,i,hi⟩ := coh _ (internal h hw Hn) (dense he (fun i => (hs n i).2.1))
  exact Set.mem_iUnion.mpr ⟨i,cone_prefix hi⟩

theorem in_random (t : Tables) (pb : pullbacks) (ct : CylinderTables)
    (S : RandomModel M) {x : Cantor} (hx : x ∈ R M) (hz : real z ∈ S.ext x) :
    ¬ CohenOver M z := by
  obtain ⟨c,hc,rfl⟩ := (S.realization h.models hx).mp hz
  exact avoids h t ct hc (push_avoids pb h hc hx)

theorem in_one (t : Tables) (pb : pullbacks) (ct : CylinderTables) {W : ZFSet.{0}}
    (w : One t h W) (hz : real z ∈ W) : ¬ CohenOver M z := by
  rcases w with rfl|⟨x,hx,rfl⟩
  · obtain ⟨x,hx⟩ := (R_ae _ h.count).exists
    exact in_random h t pb ct (h.stage t) hx ((h.stage t).ground_subset hx hz)
  · exact in_random h t pb ct _ hx hz

end Narrow
end IU1084
end

/- Extension1084.lean -/
/-! Elementary set existence in a genuine generic extension. In particular
the power object is formed from a single bounded family of names. -/
noncomputable section
namespace IU1084.Forcing
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}} (h : Ground M) (P : InternalForcing M)
variable {G : Set P.Conditions} (hg : Generic P G)
local notation "W" => extension P G
local notation "ev" => val P G

structure ZF (N : ZFSet.{0}) : Prop where
  trans : N.IsTransitive
  empty : (∅ : ZFSet) ∈ N
  infinity : ZFSet.omega ∈ N
  pairs : ∀ x ∈ N, ∀ y ∈ N, ({x,y} : ZFSet) ∈ N
  unions : ∀ x ∈ N, sUnion x ∈ N
  powers : ∀ x ∈ N, ∃ y ∈ N, ∀ z ∈ N, z ∈ y ↔ z ⊆ x
  sep : Separation N
  repl : Replacement N

include h hg

theorem sub : M ⊆ W := by
  intro x hx
  exact (mem_extension _ _ _).mpr ⟨_,checkName_mem P h.chk hx,hereditary_checkName _ _,
    (val_checkName P G hg.nonempty x).symm⟩

theorem envelope {X : ZFSet.{0}} (hX : X ∈ M) :
    ∃ A ∈ W, ∀ z, z ∈ A ↔ ∃ t ∈ X, HereditaryName P t ∧ z = ev t := by
  let Y := X.sep (name M P.carrier)
  have hy : Y ∈ M := h.cut hX (fun _ => ⟨_,P.carrier_mem⟩)
    (namesD h 1 0) (fun _ => Iff.rfl)
  have hn : HereditaryName P (prod Y P.carrier) := by
    apply (hereditaryName_iff _ _).mpr
    intro e he
    obtain ⟨t,ht,q,hq,rfl⟩ := mem_prod.mp he
    exact ⟨_,⟨q,hq⟩,rfl,(name_iff h P (P.down hy ht)).mp (mem_sep.mp ht).2⟩
  refine ⟨_,(mem_extension _ _ _).mpr
    ⟨_,h.chk.toGroundBase.prod hy P.carrier_mem,hn,rfl⟩,?_⟩
  intro z
  rw [mem_val]
  constructor
  · rintro ⟨t,p,hp,_,rfl⟩
    exact ⟨t,(mem_sep.mp (pair_mem_prod.mp hp).1).1,hereditary_child P hn hp,rfl⟩
  · rintro ⟨t,ht,hn',rfl⟩
    obtain ⟨p,hp⟩ := hg.nonempty
    exact ⟨t,p,pair_mem_prod.mpr ⟨mem_sep.mpr ⟨ht,(name_iff h P (P.down hX ht)).mpr hn'⟩,
      p.property⟩,hp,rfl⟩

theorem pairing {x y : ZFSet.{0}} (hx : x ∈ W) (hy : y ∈ W) : ({x,y} : ZFSet) ∈ W := by
  obtain ⟨t,ht,nt,rfl⟩ := (mem_extension _ _ _).mp hx
  obtain ⟨u,hu,nu,rfl⟩ := (mem_extension _ _ _).mp hy
  obtain ⟨A,hA,H⟩ := envelope h P hg (h.upair ht hu)
  suffices A = ({ev t,ev u} : ZFSet) by rwa [← this]
  refine ZFSet.ext fun z => ?_
  rw [H,mem_pair]
  constructor
  · rintro ⟨w,hw,_,rfl⟩
    rcases mem_pair.mp hw with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨_,mem_pair.mpr (.inl rfl),nt,rfl⟩
    · exact ⟨_,mem_pair.mpr (.inr rfl),nu,rfl⟩

theorem separateSet {a : ZFSet.{0}} (ha : a ∈ W) {Q : Env W → Prop} (s : Env W)
    (hd : D Q) {R : ZFSet.{0} → Prop}
    (hr : ∀ z : ↥W, Q (push z s) ↔ R z.val) : a.sep R ∈ W := by
  obtain ⟨p,hp⟩ := hd
  obtain ⟨b,H⟩ := separation h P hg p s ⟨a,ha⟩
  suffices b.val = a.sep R by rw [← this]; exact b.property
  apply ZFSet.ext
  intro z
  rw [mem_sep]
  constructor
  · intro hz
    let t : ↥W := ⟨z,extension_transitive P G b.property hz⟩
    have K := (H t).mp hz
    exact ⟨K.1,(hr t).mp ((hp _).mp K.2)⟩
  · rintro ⟨hz,hh⟩
    let t : ↥W := ⟨z,extension_transitive P G ha hz⟩
    exact (H t).mpr ⟨hz,(hp _).mpr ((hr t).mpr hh)⟩

theorem unions {a : ZFSet.{0}} (ha : a ∈ W) : sUnion a ∈ W := by
  obtain ⟨t,ht,nt,rfl⟩ := (mem_extension _ _ _).mp ha
  obtain ⟨A,hA,H⟩ := envelope h P hg (h.union (h.union (h.union (h.union (h.union ht)))))
  have hh : A.sep (fun z => z ∈ sUnion (ev t)) ∈ W := by
    apply separateSet h P hg hA (fun _ => ⟨_,ha⟩)
      (Q := fun s => ∃ b ∈ W, b ∈ (s 1).val ∧ (s 0).val ∈ b)
    · exact D.ex ((D.mem 0 2).conj (D.mem 1 0))
    · intro z
      rw [mem_sUnion]
      exact ⟨by rintro ⟨b,_,hb,hz⟩; exact ⟨_,hb,hz⟩,
        by rintro ⟨b,hb,hz⟩; exact ⟨_,extension_transitive _ _ ha hb,hb,hz⟩⟩
  suffices A.sep (fun z => z ∈ sUnion (ev t)) = sUnion (ev t) by rwa [← this]
  refine ZFSet.ext fun z => ?_
  rw [mem_sep]
  refine ⟨And.right,fun hz => ⟨(H z).mpr ?_,hz⟩⟩
  obtain ⟨b,hb,hz⟩ := mem_sUnion.mp hz
  obtain ⟨u,p,hu,_,rfl⟩ := (mem_val _ _ _ _).mp hb
  obtain ⟨v,q,hv,_,rfl⟩ := (mem_val _ _ _ _).mp hz
  have child := child_bound hu
  have hv' := child_bound hv
  obtain ⟨r,hr,he⟩ := mem_sUnion.mp hv'
  obtain ⟨s,hs,hr'⟩ := mem_sUnion.mp hr
  exact ⟨v,mem_sUnion.mpr ⟨r,mem_sUnion.mpr ⟨s,mem_sUnion.mpr ⟨u,child,hs⟩,hr'⟩,he⟩,
    hereditary_child P (hereditary_child P nt hu) hv,rfl⟩

set_option maxHeartbeats 1200000
theorem smallName {t z : ZFSet.{0}} (ht : t ∈ M) (nt : HereditaryName P t)
    (hz : z ∈ W) (hs : z ⊆ ev t) :
    ∃ b ∈ M, b ⊆ prod (sUnion (sUnion t)) P.carrier ∧ HereditaryName P b ∧ z = ev b := by
  obtain ⟨u,hu,nu,rfl⟩ := (mem_extension _ _ _).mp hz
  let B := (prod (sUnion (sUnion t)) P.carrier).sep (fun e => ∃ a ∈ M, ∃ p ∈ P.carrier,
    e = pair a p ∧ name M P.carrier a ∧ DecisionFormula.Member M P.carrier P.orderCode p a u)
  have hb : B ∈ M := by
    apply h.cut (h.chk.toGroundBase.prod (h.union (h.union ht)) P.carrier_mem)
      (push ⟨_,P.carrier_mem⟩ (push ⟨_,P.order_mem⟩ (fun _ => ⟨_,hu⟩)))
      (Q := fun s => ∃ a ∈ M, ∃ p ∈ (s 1).val, (s 0).val = pair a p ∧ name M (s 1).val a ∧
        DecisionFormula.Member M (s 1).val (s 2).val p a (s 3).val)
    · unfold name closedNames DecisionFormula.Member DecisionFormula.Witness
        EqFormula.Forced EqFormula.Post EqFormula.Side
      first_order h
    · exact fun _ => Iff.rfl
  have hbn : HereditaryName P B := by
    apply (hereditaryName_iff _ _).mpr
    intro e he
    obtain ⟨a,ha,p,hp,rfl,hn,_⟩ := (mem_sep.mp he).2
    exact ⟨a,⟨p,hp⟩,rfl,(name_iff h P ha).mp hn⟩
  refine ⟨B,hb,fun _ he => (mem_sep.mp he).1,hbn,?_⟩
  refine ZFSet.ext fun x => ?_
  rw [mem_val P G B]
  constructor
  · intro hx
    obtain ⟨a,q,hq,_,rfl⟩ := (mem_val _ _ _ _).mp (hs hx)
    have ha := P.child_mem ht hq
    obtain ⟨p,hp,H⟩ := (ground_atomic_mem P h.models hg ha hu).mp hx
    exact ⟨a,p,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨child_bound hq,p.property⟩,a,ha,_,p.property,rfl,
      (name_iff h P ha).mpr (hereditary_child P nt hq),
      (DecisionFormula.member_iff P h.table.toEqFragment p ha hu).mpr H⟩,hp,rfl⟩
  · rintro ⟨a,p,he,hp,rfl⟩
    obtain ⟨b,hb',q,_,eq,_,H⟩ := (mem_sep.mp he).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact (ground_atomic_mem P h.models hg hb' hu).mpr ⟨p,hp,
      (DecisionFormula.member_iff P h.table.toEqFragment p hb' hu).mp H⟩

theorem powers {a : ZFSet.{0}} (ha : a ∈ W) :
    ∃ y ∈ W, ∀ z ∈ W, z ∈ y ↔ z ⊆ a := by
  obtain ⟨t,ht,nt,rfl⟩ := (mem_extension _ _ _).mp ha
  obtain ⟨X,hX,H⟩ := h.power (h.chk.toGroundBase.prod (h.union (h.union ht)) P.carrier_mem)
  obtain ⟨A,hA,HA⟩ := envelope h P hg hX
  have hh : A.sep (fun z => z ⊆ ev t) ∈ W := by
    apply separateSet h P hg hA (fun _ => ⟨_,ha⟩)
      (Q := fun s => ∀ b ∈ W, b ∈ (s 0).val → b ∈ (s 1).val)
    · exact D.all ((D.mem 0 1).imp (D.mem 0 2))
    · intro z
      exact ⟨fun H' _ hb => H' _ (extension_transitive _ _ z.property hb) hb,fun H' _ _ hb => H' hb⟩
  refine ⟨_,hh,fun z hz => mem_sep.trans ⟨And.right,fun h' => ⟨(HA z).mpr ?_,h'⟩⟩⟩
  obtain ⟨b,hb,hs,hn,he⟩ := smallName h P hg ht nt hz h'
  exact ⟨b,(H _ hb).mpr hs,hn,he⟩

theorem zf : ZF W where
  trans := fun _ hy _ hx => extension_transitive P G hy hx
  empty := sub h P hg h.empty
  infinity := sub h P hg h.infinity
  pairs := fun _ hx _ hy => pairing h P hg hx hy
  unions := fun _ hx => unions h P hg hx
  powers := fun _ hx => powers h P hg hx
  sep := separation h P hg
  repl := h.replacement_extension P hg

end IU1084.Forcing
end

/- Assembly1084.lean -/
/-! Convert the checked generic-extension laws to the exact nominal
ZFCModel after discharging the choice and named-cardinal clauses. -/
noncomputable section
namespace IU1084.Forcing.ZF
open IUActualGroundForcing IU1082 ZFSet IU16410
open scoped Classical
variable {N : ZFSet.{0}} (z : ZF N)

def app (f x : ↥N) : ↥N := if h : ∃ y : ↥N, pair x.val y.val ∈ f.val
  then h.choose else ⟨_,z.empty⟩

def sets (i j k : ↥N) : Sets.{1} where
  obj := ↥N
  mem := belongs
  empty := ⟨_,z.empty⟩
  pair := fun a b => ⟨_,z.pairs _ a.property _ b.property⟩
  sUnion := fun x => ⟨_,z.unions _ x.property⟩
  power := fun a => ⟨_,(z.powers _ a.property).choose_spec.1⟩
  app := z.app
  omega := ⟨_,z.infinity⟩
  omegaOne := i
  omegaTwo := j
  K := k

def OrdinalWitnesses :=
  ∃ i j k : ↥N, let U := z.sets i j k;
    (∀ a, ∃ b, U.Ordinal b ∧ U.Equinum a b) ∧
    U.Next U.omega U.omegaOne ∧ U.Next U.omegaOne U.omegaTwo ∧ U.IsAleph U.omegaOne U.K

theorem ord_pair (i j k x y : ↥N) :
    ((z.sets i j k).ordered x y : ↥N).val = pair x.val y.val := by
  change ({({x.val,x.val} : ZFSet),({x.val,y.val} : ZFSet)} : ZFSet) = _
  rw [pair_eq_singleton]
  rfl

theorem succ (i j k x : ↥N) :
    ((z.sets i j k).succ x : ↥N).val = insert x.val x.val := by
  change sUnion ({x.val,({x.val,x.val} : ZFSet)} : ZFSet) = _
  rw [sUnion_pair,pair_eq_singleton,insert_eq]
  exact ZFSet.ext fun _ => by rw [mem_union,mem_union,or_comm]

theorem isModel (ho : z.OrdinalWitnesses) :
    ∃ U : ZFCModel.{1}, ∃ e : U.obj ≃ ↥N, ∀ x y, U.mem x y ↔ (e x).val ∈ (e y).val := by
  obtain ⟨i,j,k,c,h1,h2,hk⟩ := ho
  let U := z.sets i j k
  suffices U.ZFC by
    exact ⟨⟨U,this⟩,Equiv.refl _,fun _ _ => Iff.rfl⟩
  refine {
    ext := ?_
    empty_spec := fun x => notMem_empty _
    pair_spec := ?_
    union_spec := ?_
    power_spec := ?_
    infinity := ?_
    foundation := ?_
    separation := z.sep
    replacement := ?_
    application := ?_
    choice := c
    omegaOne_spec := h1
    omegaTwo_spec := h2
    K_spec := hk }
  · intro a b H
    apply Subtype.ext
    refine ZFSet.ext fun x => ?_
    exact ⟨fun ha => (H ⟨x,z.trans.mem_trans ha a.property⟩).mp ha,
      fun hb => (H ⟨x,z.trans.mem_trans hb b.property⟩).mpr hb⟩
  · intro a b x
    change (x : ↥N).val ∈ ({(a : ↥N).val,(b : ↥N).val} : ZFSet) ↔ _
    rw [mem_pair]
    exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm
  · intro a x
    change (x : ↥N).val ∈ sUnion (a : ↥N).val ↔ _
    rw [mem_sUnion]
    exact ⟨fun ⟨b,hb,hx⟩ => ⟨⟨b,z.trans.mem_trans hb a.property⟩,hb,hx⟩,
      fun ⟨b,hb,hx⟩ => ⟨(b : ↥N).val,hb,hx⟩⟩
  · intro a x
    refine ((z.powers _ (a : ↥N).property).choose_spec.2 _ (x : ↥N).property).trans ?_
    exact ⟨fun H _ hx => H hx,fun H y hy => H ⟨y,z.trans.mem_trans hy x.property⟩ hy⟩
  · refine ⟨⟨omega_zero,?_⟩,?_⟩
    · intro x hx
      change ((z.sets i j k).succ x : ↥N).val ∈ ZFSet.omega
      rw [z.succ i j k x]
      exact omega_succ hx
    · intro a ha x hx
      obtain ⟨n,hn⟩ := (omega_iff _).mp hx
      have H (m) : nat m ∈ (a : ↥N).val := by
        induction m with
        | zero => rw [nat_zero]; exact ha.1
        | succ m ih =>
          have K := ha.2 ⟨_,z.trans.mem_trans ih a.property⟩ ih
          change ((z.sets i j k).succ _ : ↥N).val ∈ a.val at K
          rw [z.succ] at K
          rw [nat_succ]
          exact K
      change (x : ↥N).val ∈ (a : ↥N).val
      exact hn ▸ H n
  · intro a ha
    have ne : Set.Nonempty {x | x ∈ (a : ↥N).val} := by
      rcases eq_empty_or_nonempty (a : ↥N).val with he|he
      · exact (ha (Subtype.ext he)).elim
      · exact he
    let A := {x | x ∈ (a : ↥N).val}
    let m := ZFSet.mem_wf.min A ne
    have hm : m ∈ (a : ↥N).val := ZFSet.mem_wf.min_mem _ ne
    exact ⟨⟨m,z.trans.mem_trans hm a.property⟩,hm,fun x hx hx' =>
      ZFSet.mem_wf.not_lt_min A (show (x : ↥N).val ∈ A from hx') hx⟩
  · intro p s a H
    exact z.repl p s a (fun x hx => H x hx)
  · intro f x y hy hu
    change ((z.sets i j k).ordered x y : ↥N).val ∈ (f : ↥N).val at hy
    rw [z.ord_pair i j k x y] at hy
    have e : ∃ u : ↥N, pair (x : ↥N).val u.val ∈ f.val := ⟨y,hy⟩
    change z.app f x = y
    unfold app
    rw [dite_eq_left e]
    apply hu
    change ((z.sets i j k).ordered x e.choose : ↥N).val ∈ f.val
    rw [z.ord_pair i j k x e.choose]
    exact e.choose_spec

end IU1084.Forcing.ZF

namespace IU1084
open IUActualGroundForcing IU1082
open InvariantsUniversality.JPCube (Cantor)

/-- The remaining well-order and internal cardinal witnesses for the actual
generic extensions. This contains no instances of the two axiom schemes. -/
def StageOrdinals : Prop :=
  ∀ {M : ZFSet.{0}} (h : Ground M) (S : RandomModel M) (x : Cantor) (hx : x ∈ R M),
    (Forcing.zf h S.P (S.generic hx)).OrdinalWitnesses

theorem preservation (ho : StageOrdinals) : Preservation :=
  fun h S d hd => (Forcing.zf h S.P (S.generic hd)).isModel (ho h S d hd)

end IU1084
end

/- Choice1084.lean -/
/-! Internal matrix choice from the nominal first-order choice axiom. -/
noncomputable section
namespace IU1084.Choice
open IUActualGroundForcing IU1082 ZFSet IU16410
variable {M : ZFSet.{0}} (h : Ground M)

def Index (F X : ZFSet.{0}) : Prop :=
  (∀ x ∈ X, ∃ i, pair x i ∈ F) ∧
  (∀ x i y j, pair x i ∈ F → pair y j ∈ F →
    (i = j → x = y) ∧ (i = j ∨ i ∈ j ∨ j ∈ i))

theorem upair_iso (U : ZFCModel.{1}) (e : U.obj ≃ ↥M)
    (he : ∀ a b, U.mem a b ↔ (e a).val ∈ (e b).val)
    (ht : M.IsTransitive) (a b : U.obj) :
    (e (U.pair a b)).val = ({(e a).val,(e b).val} : ZFSet) := by
  refine ZFSet.ext fun x => ?_
  rw [mem_pair]
  constructor
  · intro hx
    obtain ⟨t,hh⟩ := e.surjective ⟨_,ht.mem_trans hx (e _).property⟩
    have H := (U.laws.pair_spec a b t).mp ((he _ _).mpr (by rw [hh]; exact hx))
    rcases H with rfl|rfl
    · exact Or.inl (congrArg Subtype.val hh.symm)
    · exact Or.inr (congrArg Subtype.val hh.symm)
  · rintro (rfl|rfl)
    · exact (he _ _).mp ((U.laws.pair_spec a b _).mpr (.inl rfl))
    · exact (he _ _).mp ((U.laws.pair_spec a b _).mpr (.inr rfl))

include h

theorem index {X} (hx : X ∈ M) : ∃ F ∈ M, Index F X := by
  obtain ⟨U,e,he⟩ := h.model
  obtain ⟨a,ha⟩ := e.surjective ⟨X,hx⟩
  obtain ⟨b,hb,f,hf,inj,_⟩ := U.laws.choice a
  have op (x y : U.obj) : (e (U.ordered x y)).val = pair (e x).val (e y).val := by
    unfold Sets.ordered Sets.singleton
    rw [upair_iso U e he h.transitive,upair_iso U e he h.transitive,
      upair_iso U e he h.transitive,pair_eq_singleton]
    rfl
  have entry (x i) (hp : pair x i ∈ (e f).val) :
      ∃ t, U.mem t a ∧ x = (e t).val ∧ i = (e (U.app f t)).val := by
    obtain ⟨p,hp'⟩ := e.surjective ⟨_,h.transitive.mem_trans hp (e f).property⟩
    obtain ⟨t,ht,rfl⟩ := hf.1 p ((he _ _).mpr (by rw [hp']; exact hp))
    have eq := congrArg Subtype.val hp'
    rw [op] at eq
    exact ⟨t,ht,(pair_inj.mp eq).1.symm,(pair_inj.mp eq).2.symm⟩
  refine ⟨_,(e f).property,?_,?_⟩
  · intro x hx'
    obtain ⟨t,ht⟩ := e.surjective ⟨_,h.transitive.mem_trans hx' hx⟩
    have hp := (he _ _).mp (hf.2 t ((he _ _).mpr (by rw [ht,ha]; exact hx'))).2
    rw [op,ht] at hp
    exact ⟨_,hp⟩
  · intro x i y j h1 h2
    obtain ⟨t,ht,rfl,rfl⟩ := entry _ _ h1
    obtain ⟨u,hu,rfl,rfl⟩ := entry _ _ h2
    refine ⟨fun eq => congrArg (fun z => (e z).val) (inj _ _ ht hu
      (e.injective (Subtype.ext eq))),?_⟩
    rcases hb.2.2 _ _ (hf.2 _ ht).1 (hf.2 _ hu).1 with eq|l|r
    · rw [eq]
      exact .inl rfl
    · exact .inr (.inl ((he _ _).mp l))
    · exact .inr (.inr ((he _ _).mp r))

def First (M H F n k x : ZFSet.{0}) :=
  pair (pair n k) x ∈ H ∧ ∃ i ∈ M, pair x i ∈ F ∧
    ∀ y ∈ M, pair (pair n k) y ∈ H → ∀ j ∈ M, pair y j ∈ F → ¬ j ∈ i

theorem select {H F} (hh : H ∈ M) (hf : F ∈ M)
    (idx : Index F (sUnion (sUnion H))) {n k}
    (hex : ∃ x, pair (pair n k) x ∈ H) : ∃! x, First M H F n k x := by
  let T := {i | ∃ x, pair (pair n k) x ∈ H ∧ pair x i ∈ F}
  have ht : T.Nonempty := by
    obtain ⟨x,hx⟩ := hex
    obtain ⟨i,hi⟩ := idx.1 _ (right_mem hx)
    exact ⟨i,x,hx,hi⟩
  let i := ZFSet.mem_wf.min T ht
  obtain ⟨x,hx,hi⟩ := (show i ∈ T from ZFSet.mem_wf.min_mem T ht)
  have hm := h.right (h.transitive.mem_trans hi hf)
  have Hmin : ∀ y, pair (pair n k) y ∈ H → ∀ j, pair y j ∈ F → ¬ j ∈ i :=
    fun _ hy _ hj => ZFSet.mem_wf.not_lt_min T (show _ ∈ T from ⟨_,hy,hj⟩)
  refine ⟨x,⟨hx,i,hm,hi,fun y _ hy j _ => Hmin y hy j⟩,?_⟩
  rintro y ⟨hy,j,_,hj,hmin⟩
  obtain ⟨e,eq|lt|gt⟩ := idx.2 _ _ _ _ hj hi
  · exact e eq
  · exact (Hmin _ hy _ hj lt).elim
  · exact (hmin _ (h.right (h.transitive.mem_trans hx hh)) hx _ hm hi gt).elim

set_option maxHeartbeats 1500000
theorem choice : RandomRaw.MatrixChoice M := by
  intro H hh hex
  obtain ⟨F,hf,idx⟩ := index h (h.union (h.union hh))
  have L (n k) := select h hh hf idx (hex n k)
  choose u hu hu' using L
  have hm (n k) := h.right (h.transitive.mem_trans (hu n k).1 hh)
  refine ⟨u,?_,fun n k => (hu n k).1⟩
  let R (n k e : ZFSet.{0}) := ∃ x ∈ M, First M H F n k x ∧ e = pair k x
  have row (n k : ℕ) (e : ZFSet.{0}) : R (nat n) (nat k) e ↔ e = pair (nat k) (u n k) := by
    constructor
    · rintro ⟨x,_,hx,rfl⟩
      rw [hu' n k _ hx]
    · rintro rfl
      exact ⟨_,hm _ _,hu _ _,rfl⟩
  have rows (n) : graph (u n) ∈ M := by
    apply h.formGraph _ (P := R (nat n)) _ (hm n) (fun k e _ => row n k e)
    apply h.replacement (Q := fun s => ∃ x ∈ M,
      First M (s 2).val (s 3).val (s 4).val (s 1).val x ∧ (s 0).val = pair (s 1).val x)
      (push ⟨_,hh⟩ (push ⟨_,hf⟩ (fun _ => ⟨_,h.num n⟩)))
    · unfold First
      first_order h
    · exact fun _ _ => Iff.rfl
  refine h.formGraph _ (P := fun n y => ∃ a ∈ M, y = pair n a ∧
    ∀ e ∈ M, e ∈ a ↔ ∃ k ∈ ZFSet.omega, R n k e) ?_ rows ?_
  · apply h.replacement (Q := fun s => ∃ a ∈ M, (s 0).val = pair (s 1).val a ∧
      ∀ e ∈ M, e ∈ a ↔ ∃ k ∈ (s 2).val, ∃ x ∈ M,
        First M (s 3).val (s 4).val (s 1).val k x ∧ e = pair k x)
      (push ⟨_,h.infinity⟩ (push ⟨_,hh⟩ (fun _ => ⟨_,hf⟩)))
    · unfold First
      first_order h
    · exact fun _ _ => Iff.rfl
  · intro n y _
    have E (e) : e ∈ graph (u n) ↔ ∃ k ∈ ZFSet.omega, R (nat n) k e := by
      constructor
      · intro he
        obtain ⟨k,rfl⟩ := mem_range.mp he
        exact ⟨_,nat_omega k,(row _ _ _).mpr rfl⟩
      · rintro ⟨k,hk,hR⟩
        obtain ⟨i,rfl⟩ := (omega_iff _).mp hk
        exact mem_range.mpr ⟨i,((row _ _ _).mp hR).symm⟩
    constructor
    · rintro ⟨a,ha,rfl,H'⟩
      have e : a = graph (u n) := ZFSet.ext fun e => ⟨fun he => (E _).mpr
        ((H' e (h.transitive.mem_trans he ha)).mp he),fun he =>
        (H' e (h.transitive.mem_trans he (rows n))).mpr ((E e).mp he)⟩
      rw [e]
    · rintro rfl
      exact ⟨_,rows n,rfl,fun e _ => E e⟩

end IU1084.Choice
end

/- Canonical1084.lean -/
/-! Defining the order and choice pools using the positive carrier,
the supplied tables of dyadic comparisons and the two recursive projections. -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet IU16410 MeasureTheory
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.JPCube (fairHaar)
variable {M : ZFSet.{0}}
namespace Canonical
open RandomRaw

def stepSpec (M O Z a b S : ZFSet.{0}) :=
  ∀ e ∈ M, e ∈ S ↔ ∃ n ∈ O, (n = Z ∧ e = pair n a) ∨ (¬n = Z ∧ e = pair n b)

theorem step_iff (h : Ground M) {a b S} (ha : a ∈ M) (hb : b ∈ M) (hs : S ∈ M) :
    stepSpec M ZFSet.omega (nat 0) a b S ↔ S = graph (fun n => if n = 0 then a else b) := by
  have eq (e) : e ∈ graph (fun n => if n = 0 then a else b) ↔
      ∃ n ∈ ZFSet.omega, (n = nat 0 ∧ e = pair n a) ∨ (¬n = nat 0 ∧ e = pair n b) := by
    constructor
    · intro he
      obtain ⟨n,rfl⟩ := mem_range.mp he
      refine ⟨_,nat_omega n,?_⟩
      by_cases hn : n = 0 <;> simp [hn,nat_injective.eq_iff]
    · rintro ⟨n,hn,H⟩
      obtain ⟨n,rfl⟩ := (omega_iff _).mp hn
      refine mem_range.mpr ⟨n,?_⟩
      rcases H with ⟨e',rfl⟩|⟨e',rfl⟩ <;> rw [nat_injective.eq_iff] at e' <;> simp [e']
  constructor
  · intro H
    exact ZFSet.ext fun e => ⟨fun he => (eq e).mpr ((H _ (h.transitive.mem_trans he hs)).mp he),
      fun he => (H _ (h.transitive.mem_trans he (h.step ha hb))).mpr ((eq e).mp he)⟩
  · rintro rfl e _
    exact eq e

def comparison (M O Z I C a b : ZFSet.{0}) :=
  ∃ S ∈ M, stepSpec M O Z (pair Z a) (pair Z (pair Z b)) S ∧ pair Z (pair I S) ∉ C

theorem cmp_iff (h : Ground M) (p q : ↥(carrier M)) :
    comparison M ZFSet.omega (nat 0) (nat 1) (carrier M) p.val q.val ↔
      pair p.val q.val ∈ RandomRaw.order M := by
  let a := code p
  let b := code q
  let S := graph fun n => if n = 0 then a.neg.raw else b.neg.neg.raw
  have ha := h.chk.toGroundBase.pair (h.num 0) (ground p)
  have hb := h.chk.toGroundBase.pair (h.num 0)
    (h.chk.toGroundBase.pair (h.num 0) (ground q))
  have hs : S ∈ M := h.step ha hb
  have he : (a.meet b.neg).raw = pair (nat 0) (pair (nat 1) S) := by
    change pair (nat 0) (pair (nat 1) (graph fun n => (if n = 0 then a.neg else b.neg.neg).raw)) = _
    simp only [S,apply_ite Code.raw]
  have ht : (a.meet b.neg).raw ∈ M := by
    rw [he]
    exact h.chk.toGroundBase.pair (h.num 0) (h.chk.toGroundBase.pair (h.num 1) hs)
  have H : pair (nat 0) (pair (nat 1) S) ∉ carrier M ↔ pair p.val q.val ∈ RandomRaw.order M := by
    rw [← he,order_iff,carrier,mem_sep,and_iff_right ht]
    constructor
    · intro hn
      by_contra hne
      exact hn ⟨a.meet b.neg,rfl,by rw [Code.denote_meet,Code.denote]; exact hne⟩
    · rintro hz ⟨c,hc,hne⟩
      rw [Code.raw_injective hc,Code.denote_meet,Code.denote] at hne
      exact hne hz
  have A : pair (nat 0) p.val ∈ M := by rw [← raw p]; exact ha
  have B : pair (nat 0) (pair (nat 0) q.val) ∈ M := by rw [← raw q]; exact hb
  have E (T) (ht' : T ∈ M) : stepSpec M ZFSet.omega (nat 0) (pair (nat 0) p.val)
      (pair (nat 0) (pair (nat 0) q.val)) T ↔ T = S := by
    rw [step_iff h A B ht',← raw p,← raw q]
    exact Iff.rfl
  exact ⟨fun ⟨T,ht',H',hn⟩ => H.mp ((E _ ht').mp H' ▸ hn),
    fun hp => ⟨_,hs,(E _ hs).mpr rfl,H.mpr hp⟩⟩

set_option maxHeartbeats 1600000

theorem order (h : Ground M) (hc : carrier M ∈ M) : RandomRaw.order M ∈ M := by
  let R (e : ZFSet.{0}) := ∃ a ∈ carrier M, ∃ b ∈ carrier M, e = pair a b ∧
    comparison M ZFSet.omega (nat 0) (nat 1) (carrier M) a b
  have H : (prod (carrier M) (carrier M)).sep R ∈ M := by
    apply h.cut (h.chk.toGroundBase.prod hc hc)
      (push ⟨_,hc⟩ (push ⟨_,h.infinity⟩ (push ⟨_,h.num 0⟩ (fun _ => ⟨_,h.num 1⟩))))
      (Q := fun s => ∃ a ∈ (s 1).val, ∃ b ∈ (s 1).val, (s 0).val = pair a b ∧
        comparison M (s 2).val (s 3).val (s 4).val (s 1).val a b)
    · unfold comparison stepSpec
      first_order h
    · exact fun _ => Iff.rfl
  suffices RandomRaw.order M = (prod (carrier M) (carrier M)).sep R by rwa [this]
  refine ZFSet.ext fun e => ?_
  rw [mem_sep]
  constructor
  · intro he
    obtain ⟨a,ha,b,hb,rfl,_⟩ := mem_pairSep.mp he
    exact ⟨pair_mem_prod.mpr ⟨ha,hb⟩,a,ha,b,hb,rfl,(cmp_iff h ⟨_,ha⟩ ⟨_,hb⟩).mpr he⟩
  · rintro ⟨_,a,ha,b,hb,rfl,H'⟩
    exact (cmp_iff h ⟨_,ha⟩ ⟨_,hb⟩).mp H'

def test (Ω F G C O L D n k p : ZFSet.{0}) :=
  p ∈ C ∧ pair n p ∈ D ∧ ∃ q ∈ C, pair q p ∈ O ∧
    ∃ u ∈ Ω, pair u n ∈ F ∧ pair u k ∈ G ∧ pair (pair q n) u ∈ L

def rows (Ω F G C O L D e Z z : ZFSet.{0}) :=
  ∃ n ∈ Ω, ∃ k ∈ Ω, ∃ p ∈ Z, z = pair (pair n k) p ∧
    (test Ω F G C O L D n k p ∨ (¬ ∃ q ∈ C, test Ω F G C O L D n k q) ∧ p = e)

def left := graph fun i => nat i.unpair.1
def right := graph fun i => nat i.unpair.2

theorem test_iff (C O L D p : ZFSet.{0}) (n k : ℕ) :
    test ZFSet.omega left right C O L D (nat n) (nat k) p ↔ candidate C O L D n k p := by
  unfold test candidate
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun q =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u,hu,h1,h2,h3⟩
    obtain ⟨i,rfl⟩ := (omega_iff _).mp hu
    simp only [left,right,mem_graph,nat_injective.eq_iff] at h1 h2
    rwa [← h1,← h2,Nat.pair_unpair, h1]
  · intro hh
    exact ⟨_,nat_omega (Nat.pair n k),by simp [left,mem_graph],by simp [right,mem_graph],hh⟩

theorem pools (h : Ground M) (sym : Symmetry M) (C : ZFSet.{0}) (hc : C ∈ M)
    (O : ZFSet.{0}) (ho : O ∈ M) (L : ZFSet.{0}) (hl : L ∈ M) (D : ZFSet.{0}) (hd : D ∈ M)
    (e : ZFSet.{0}) (he : e ∈ M) : pool C O L D e ∈ M := by
  have h1 : left ∈ M := sym.recursive _ ActualTotalRecursiveIn.left
  have h2 : right ∈ M := sym.recursive _ ActualTotalRecursiveIn.right
  have hi := h.insertMem he hc
  let X := prod (prod ZFSet.omega ZFSet.omega) (insert e C)
  let R := rows ZFSet.omega left right C O L D e (insert e C)
  have H : X.sep R ∈ M := by
    apply h.cut (h.chk.toGroundBase.prod (h.chk.toGroundBase.prod h.infinity h.infinity) hi)
      (push ⟨_,h.infinity⟩ (push ⟨_,h1⟩ (push ⟨_,h2⟩ (push ⟨_,hc⟩ (push ⟨_,ho⟩
      (push ⟨_,hl⟩ (push ⟨_,hd⟩ (push ⟨_,he⟩ (fun _ => ⟨_,hi⟩)))))))))
      (Q := fun s => rows (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val (s 6).val
        (s 7).val (s 8).val (s 9).val (s 0).val)
    · unfold rows test
      first_order h
    · exact fun _ => Iff.rfl
  have eq (n k : ℕ) : (∃ q ∈ C, test ZFSet.omega left right C O L D (nat n) (nat k) q) ↔
      ∃ q, candidate C O L D n k q := by
    simp only [test_iff]
    exact ⟨fun ⟨q,_,hq⟩ => ⟨q,hq⟩,fun ⟨q,hq⟩ => ⟨q,hq.1,hq⟩⟩
  suffices pool C O L D e = X.sep R by rwa [this]
  refine ZFSet.ext fun z => ?_
  rw [mem_sep]
  constructor
  · intro hz
    obtain ⟨i,hi',p,hp,rfl,n,k,rfl,hh⟩ := mem_pairSep.mp hz
    refine ⟨pair_mem_prod.mpr ⟨hi',hp⟩,_,nat_omega n,_,nat_omega k,p,hp,rfl,?_⟩
    rw [test_iff,eq]
    exact hh
  · rintro ⟨_,n,hn,k,hk,p,_,rfl,hh⟩
    obtain ⟨n,rfl⟩ := (omega_iff _).mp hn
    obtain ⟨k,rfl⟩ := (omega_iff _).mp hk
    rw [test_iff,eq] at hh
    exact (mem_pool _ _ _ _ _ _ _ _).mpr hh

end Canonical

structure MeasureTables : Prop where
  positive : ∀ {V : ZFSet.{0}}, Ground V → RandomRaw.carrier V ∈ V
  labels : ∀ {V : ZFSet.{0}}, Ground V → ∃ L ∈ V, RandomRaw.Labels V L

theorem measureTables (m : MeasureTables) (sym : ∀ {V : ZFSet.{0}}, Ground V → Symmetry V) :
    Tables where
  positive := m.positive
  order := fun h => Canonical.order h (m.positive h)
  labels := m.labels
  pools := fun h => Canonical.pools h (sym h)
  choice := fun h => Choice.choice h

end IU1084
end

/- Order1084.lean -/
/-! The printed proof on the actual random domains, conditional only on the
explicit outstanding producers. No assumed comparison of stages or reductions. -/
noncomputable section
namespace IU1084
open IUActualGroundForcing IU1082 ZFSet MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
variable {M A B V W : ZFSet.{0}} {t : Tables} {h : Ground M}

def SymmetryInput : Prop := ∀ {V : ZFSet.{0}}, Ground V → Symmetry V
def FiniteInput : Prop := ∀ {V : ZFSet.{0}}, Ground V → FiniteFragment V

theorem pull_codes (t : Tables) (sym : SymmetryInput) : pullbacks := by
  intro V h c hc a ha
  refine ⟨_,(sym h).toPullbackClosure.code_pull (h.stage t) hc ha,?_⟩
  apply Code.denote_pullBit
  intro i x
  simp [evaluate]

theorem common_extension (pr : Preservation) (sym : SymmetryInput) (fin : FiniteInput)
    (ha : Ground A) (hb : Ground B) (S : RandomModel A) (T : RandomModel B)
    {f : R A → R B} (hf : Weak S T f) :
    ∃ x ∈ R B, ∀ b, real b ∈ A → real b ∈ T.ext x :=
  SourceInclusion.witness S (read_source S T f hf (hb.truth T.P)
    (sym ha) (fun _ hx => fin (hb.extension pr T hx)))

theorem One.above (k : DistributionInputs) (pr : Preservation)
    (a : One t h A) (w : One t h W) (inc : ∀ b, real b ∈ A → real b ∈ W) :
    One t (a.ground pr) W := by
  obtain ⟨x,hx,H⟩ := a.generator
  exact intermediate k pr a w (H (w.ground pr) w.sub (inc _ hx))

theorem One.factor (k : DistributionInputs) (g : Ground A) {b : Cantor}
    (w : One t g W) (hb : real b ∈ W) (hn : real b ∉ A) :
    ∃ d ∈ R A, Reads A b d ∧ Reads A d b := by
  rcases w with rfl|⟨x,hx,rfl⟩
  · exact (hn hb).elim
  · exact factor_below k g (g.stage t) hx hb hn

theorem weak_subset (pr : Preservation) (sym : SymmetryInput) (fin : FiniteInput)
    (k : DistributionInputs) (ct : CylinderTables) (cover : UpdatedNullSections)
    (op : OldProduct) (a : One t h A) (b : One t h B)
    (S : RandomModel A) (T : RandomModel B) {f : R A → R B} (hf : Weak S T f) :
    B ⊆ A := by
  have ga := a.ground pr
  have gb := b.ground pr
  obtain ⟨u,hu,gen⟩ := b.generator
  apply gen ga a.sub
  by_contra hn
  obtain ⟨x,hx,inc⟩ := common_extension pr sym fin ga gb S T hf
  have w := b.iterate pr cover T hx
  have wa := a.above k pr w inc
  obtain ⟨d,hd,rd,_⟩ := One.factor k ga wa (T.ground_subset hx hu) hn
  obtain ⟨r,hr,_old,hcohen⟩ := op ga S d hd
  have gr := ga.extension pr S hr
  let U := gr.stage t
  have red := interleave_reduces pr cover ga S U hr
  obtain ⟨y,hy,inc'⟩ := common_extension pr sym fin gr gb U T
    (weak_comp (red.weak gr) hf)
  have w' := b.iterate pr cover T hy
  have wa' := a.above k pr w' (fun _ hz => inc' _ (S.ground_subset hr hz))
  have gw := gb.extension pr T hy
  have hu' := T.ground_subset hy hu
  have hd' := rd.mem gw wa'.sub hu'
  have hr' := inc' _ (S.self_mem hr)
  exact Narrow.in_one ga t k.pb ct wa' (gw.xor hd' hr') hcohen

/-- The remaining analytical constructions are measure statements and
equations on ground code graphs. Pullback is supplied by the existing donor. -/
structure LawInputs : Prop where
  push : ∀ {V : ZFSet.{0}}, Ground V → ∀ c, Coded V c → Calibration V (law c)
  conditional : ∀ {V : ZFSet.{0}}, Ground V → ∀ (S : RandomModel V) c, Coded V c →
    ∃ D : Disintegration V S c, ∀ d ∈ R V, Calibration (S.ext d) (D.K d)

/-- Scoped body. This is NOT a proof that the additional input propositions
hold. The final three comparisons are exactly those of §10.8.4. -/
theorem reverse_inclusion_over_one_random_ground_scoped
    (m : MeasureTables) (ord : StageOrdinals) (sym : SymmetryInput) (fin : FiniteInput)
    (laws : LawInputs) (ct : CylinderTables) (cover : UpdatedNullSections) (op : OldProduct)
    {M A B : ZFSet.{0}} (hM : Ground M)
    (hA : One (measureTables m sym) hM A) (hB : One (measureTables m sym) hM B) :
    let t := measureTables m sym
    let pr : Preservation := preservation ord
    let S := (hA.ground pr).stage t
    let T := (hB.ground pr).stage t
    let W := ∃ f : IU1082.R A → IU1082.R B,
      IU1082.Weak S T f
    let D := ∃ f : IU1082.R A → IU1082.R B,
      Measurable f ∧
      ∀ x y, S.E x.val y.val ↔ T.E (f x).val (f y).val
    (W ↔ D) ∧ (D ↔ B ⊆ A) := by
  let t := measureTables m sym
  let pr : Preservation := preservation ord
  let S := (hA.ground pr).stage t
  let T := (hB.ground pr).stage t
  have k : DistributionInputs := ⟨pull_codes t sym,laws.push,laws.conditional⟩
  have down : B ⊆ A → ∃ f, Reduction S T f := fun hs =>
    (intermediate k pr hB hA hs).reduction pr cover S T
  have up : (∃ f, Weak S T f) → B ⊆ A := by
    rintro ⟨f,hf⟩
    exact weak_subset pr sym fin k ct cover op hA hB S T hf
  have weak : (∃ f, Reduction S T f) → ∃ f, Weak S T f := by
    rintro ⟨f,hf⟩
    exact ⟨f,hf.weak (hA.ground pr)⟩
  exact ⟨⟨fun h => down (up h),weak⟩,⟨fun h => up (weak h),down⟩⟩

end IU1084
end
