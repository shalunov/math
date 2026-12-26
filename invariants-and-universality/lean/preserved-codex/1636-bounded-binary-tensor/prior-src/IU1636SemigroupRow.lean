import IU1636SemigroupExact
import IU1636NodeEmbedding

/-! Both sides of the zero-semigroup row in the actual extension.
A theory is a Boolean subset of all pairs of words. Its triple-law
value may be strictly between bottom and top. -/
noncomputable section
namespace IU.Model1636.Hosts.Semi
open Steps Cardinal IU1632 IU1645 IU.Root.Ch17.JointGroups.Boundary
open EastonBV EastonGround LockedRows Nodes
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {E : Theory A} {o : Point A}
    {G : Semi A} {p : A} {W : Name A}

def bad (E : Theory A) : A := ⨆ p : {p // Counter E p}, p.val

def nilWord : Word × Word := (.mul (.mul (.var 0) (.var 1)) (.var 2),.zero)
def addNil (E : Theory A) : Theory A := fun w => if w = nilWord then ⊤ else E w

theorem add_triple (E : Theory A) : Triple (addNil E) := by
  intro q M o ho a b c ha hb hc
  let v (n : ℕ) := if n = 0 then a else if n = 1 then b else c
  have hv (n : ℕ) : M.has q (v n) := by
    unfold v
    split
    · exact ha
    · split
      · exact hb
      · exact hc
  exact ho.eqns q le_rfl nilWord (by simp [addNil]) v hv

theorem forget (h : G.Models p (addNil E) o) : G.Models p E o := by
  refine ⟨h.toLaws,h.zero,h.left,h.right,fun q hq w hw => h.eqns q hq w ?_⟩
  unfold addNil
  split
  · exact le_top
  · exact hw

theorem bad_iff (E : Theory A) : bad E = ⊥ ↔ Triple E := by
  constructor
  · intro h q M o hm a b c ha hb hc
    let e := (M.mul (M.mul a b) c).agree o
    have hn : Counter E (q ⊓ eᶜ) := ⟨M,o,hm.restrict inf_le_left,a,b,c,
      inf_le_left.trans ha,inf_le_left.trans hb,inf_le_left.trans hc,inf_le_right⟩
    change q ≤ e
    rw [← compl_compl e,le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    exact (le_iSup (fun x : {p // Counter E p} => x.val) ⟨_,hn⟩).trans_eq h
  · intro h
    apply bot_unique
    refine iSup_le fun q => ?_
    obtain ⟨M,o,hm,a,b,c,ha,hb,hc,hn⟩ := q.property
    exact (le_inf (h _ M o hm _ _ _ ha hb hc) hn).trans_eq inf_compl_eq_bot

theorem include_nil (h : G.Models p E o) (hp : p ≤ (bad E)ᶜ) : G.Models p (addNil E) o := by
  refine ⟨h.toLaws,h.zero,h.left,h.right,?_⟩
  intro q hq w hw v hv
  by_cases he : w = nilWord
  · subst w
    let e := (G.mul (G.mul (v 0) (v 1)) (v 2)).agree o
    have hn : Counter E (q ⊓ eᶜ) :=
      ⟨G,o,h.restrict (inf_le_left.trans hq),v 0,v 1,v 2,inf_le_left.trans (hv 0),
        inf_le_left.trans (hv 1),inf_le_left.trans (hv 2),inf_le_right⟩
    change q ≤ e
    rw [← compl_compl e,le_compl_iff_disjoint_right,disjoint_iff_inf_le]
    have hb : q ⊓ eᶜ ≤ bad E := le_iSup_of_le ⟨_,hn⟩ le_rfl
    exact (le_inf hb (inf_le_left.trans (hq.trans hp))).trans_eq inf_compl_eq_bot
  · exact h.eqns q hq w (by simpa only [addNil,ite_eq_right he] using hw) v hv

theorem Counter.restrict (h : Counter E p) {q : A} (hq : q ≤ p) : Counter E q := by
  obtain ⟨M,u,hm,a,b,c,ha,hb,hc,hn⟩ := h
  exact ⟨M,u,hm.restrict hq,a,b,c,hq.trans ha,hq.trans hb,hq.trans hc,hq.trans hn⟩

def Positive (E : Theory A) : Prop :=
  ∃ H : Semi A, ∃ z, H.Models ⊤ E z ∧
    ∀ p, ⊥ < p → p ≤ (bad E)ᶜ → ∀ G : Semi A, ∀ o, G.Models p E o →
      ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ f, G.Embeds H q f ∧ q ≤ (f o).agree z

theorem positive_host (h : NamedDecoder W) (hl : LabeledSquare W) (E : Theory A) :
    Positive E := by
  obtain ⟨r,_,hr,_,_⟩ := hl
  obtain ⟨F,_⟩ := binary h
  obtain ⟨H,_,hH⟩ := all_weak F hr
  obtain ⟨B⟩ := make (addNil E) (decoded H)
  refine ⟨B.C.object,B.C.encode 0,forget B.model,?_⟩
  intro p hp hb M u hm
  have hn := include_nil hm hb
  obtain ⟨q,hq,hqp,⟨a⟩⟩ := label H hH hn hp
  exact ⟨q,hq,hqp,a.receive B (add_triple E) (hn.restrict hqp)⟩

structure Negative (E : Theory A) : Prop where
  attained : ∀ p, (external E).Cover theta.ord p
  shorter : ∀ τ : Ordinal, τ < theta.ord → ∀ p, ⊥ < p ⊓ bad E → ¬ (external E).Cover τ p
  minimum : ∀ p, ⊥ < p ⊓ bad E → (external E).value p = ↑theta
  exact : bad E = ⊤ → (external E).Exact theta

variable {P : Type} [Preorder P] {F : Steps.Table P} {e : Roster} {L : Ladder}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

theorem negative_hosts (h : IU1635.Hyp lam theta nu) (hc : SparseSpectrum.ClosedBelow nu P)
    (hp : Protects P V nu) (hg : GuessTruth B L) (hs : #(Pair F e) ≤ theta)
    (hcc : IU1635.CC (Pair F e) lam) (hw : FinalPower D nu theta)
    (E : Theory D) : Negative E := by
  have hi := upper h (IU1635.ro_size h hs hcc) E
  have lo (τ : Ordinal) (ht : τ < theta.ord) (p : D) (hpos : ⊥ < p ⊓ bad E) :
      ¬ (external E).Cover τ p := by
    obtain ⟨q,hq,hqp,u,hu⟩ := pick hpos (show p ⊓ bad E ≤
      ⨆ t : {t // Counter E t}, t.val from inf_le_right)
    exact lower hc hp hg hcc hw hq (hqp.trans inf_le_left) (u.property.restrict hu) ht
  refine ⟨hi,lo,?_,fun htop => Problem.ofBounds hi fun τ ht p hn =>
    lo τ ht p (by rwa [htop,inf_top_eq])⟩
  intro p hn
  have ex : ∃ c : Cardinal.{0}, (external E).Cover c.ord p := ⟨theta,hi p⟩
  unfold Problem.value IU1631.System.number
  rw [dite_eq_left ex]
  apply congrArg
  apply le_antisymm (csInf_le' (s := {c : Cardinal.{0} | (external E).Cover c.ord p}) (hi p))
  exact le_csInf (s := {c : Cardinal.{0} | (external E).Cover c.ord p}) ex fun c hc' =>
    le_of_not_gt fun ht => lo _ (ord_lt_ord.mpr ht) p hn hc'

end IU.Model1636.Hosts.Semi
