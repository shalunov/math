module
public import RadiusTestExact
public import SparseAligned
public import Mathlib.Tactic.FinCases

@[expose] public section

open scoped Cardinal
universe u
namespace IU.Root.DegreeThreshold

open RadiusTest
open BlockIncidence.InternalSparse.PairedSparse
noncomputable section

variable {V : Type u}

def BalancedColor (κ : Cardinal.{u}) (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, (∀ x y, G.Adj x y → c x ≠ c y) ∧
    ∀ b : Bool, Cardinal.mk {x : V // c x = b} = κ

abbrev BalancedGuest (κ : Cardinal.{u}) := {G : CappedGraph κ //
  Cardinal.mk G.val.verts = κ ∧ G.val.graph.Connected ∧ G.val.graph.ediam = 3 ∧ BalancedColor κ G.val.graph}

abbrev HighGuest (κ θ : Cardinal.{u}) := {G : CappedGraph κ // ∀ x, θ ≤ valency G.val.graph x}

def BalancedCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : BalancedGuest κ) (H : GraphCode κ) => UnrootedValMode false G.val.val H) q

def HighInternalCover (κ θ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : HighGuest κ θ) (H : CappedGraph κ) => UnrootedValMode false G.val.val H.val) q

theorem color_walk {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) {x y : V} (w : G.Walk x y) :
    c x = flipColor w.length (c y) := by
  induction w with
  | nil => rfl
  | @cons a b z h w ih =>
    rw [SimpleGraph.Walk.length_cons,flipColor,← ih]
    have hne := hc a b h
    cases ha : c a <;> cases hb : c b <;> simp_all

theorem same_side_common {G : SimpleGraph V} (hDiam : G.ediam ≤ 3)
    (c : V → Bool) (hc : ∀ x y, G.Adj x y → c x ≠ c y)
    {x y : V} (hne : x ≠ y) (hs : c x = c y) :
    (G.commonNeighbors x y).Nonempty := by
  by_contra! h
  have hd := SimpleGraph.two_lt_edist_iff.mpr
    ⟨hne,fun h => hc x y h hs,h⟩
  have hle : G.edist x y ≤ 3 := SimpleGraph.edist_le_ediam.trans hDiam
  have he : G.edist x y = ((3 : ℕ) : ℕ∞) := le_antisymm hle (enat_next (n := 2) hd)
  obtain ⟨w,hw⟩ := G.exists_walk_of_edist_eq_coe he
  have hh := color_walk c hc w
  rw [hw,hs] at hh
  cases he : c y <;> simp [he,flipColor] at hh

theorem side_threshold {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    {G : SimpleGraph V} (hcap : ∀ x, valency G x < κ) (hDiam : G.ediam ≤ 3)
    (c : V → Bool) (hc : ∀ x y, G.Adj x y → c x ≠ c y) (x : V)
    (hs : Cardinal.mk {y : V // c y = c x} = κ) : κ.ord.cof ≤ valency G x := by
  classical
  by_contra! h
  let X := {y : V // c y = c x}
  let Z := Σ z : G.neighborSet x, G.neighborSet z.val
  let d (z : G.neighborSet x) := valency G z.val
  have hSup : (⨆ z, d z) < κ := Cardinal.iSup_lt_of_lt_cof_ord h (fun z => hcap z.val)
  have hZ : Cardinal.mk Z < κ := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ : G.neighborSet x => ⨆ z, d z) (fun z => ?_)).trans_lt ?_
    · exact le_ciSup (f := d) Cardinal.bddAbove_of_small z
    · rw [Cardinal.sum_const']
      exact Cardinal.mul_lt_of_lt hκ.aleph0_le (h.trans_le (Ordinal.cof_ord_le _)) hSup
  have hC (y : X) (hn : y.val ≠ x) : ∃ z, G.Adj x z ∧ G.Adj y.val z :=
    same_side_common hDiam c hc hn.symm y.property.symm
  let lift (y : X) : Option Z := if hy : y.val = x then none else
    some ⟨⟨(hC y hy).choose,(hC y hy).choose_spec.1⟩,
      ⟨y.val,G.adj_symm (hC y hy).choose_spec.2⟩⟩
  have hinj : Function.Injective lift := by
    intro a b hab
    apply Subtype.ext
    by_cases ha : a.val = x <;> by_cases hb : b.val = x
    · exact ha.trans hb.symm
    · simp [lift,ha,hb] at hab
    · simp [lift,ha,hb] at hab
    · simp only [lift,dite_eq_right ha,dite_eq_right hb,Option.some.injEq] at hab
      exact congrArg (fun y : Z => y.2.val) hab
  have hopt : Cardinal.mk (Option Z) < κ := by
    simpa using Cardinal.add_one_lt_of_lt hκ.aleph0_le hZ
  have hcard : Cardinal.mk X = κ := hs
  exact ((Cardinal.mk_le_of_injective hinj).trans_lt hopt).ne hcard

theorem balanced_threshold {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    {G : SimpleGraph V} (hcap : ∀ x, valency G x < κ) (hDiam : G.ediam ≤ 3)
    (hcol : BalancedColor κ G) (x : V) : κ.ord.cof ≤ valency G x := by
  obtain ⟨c,hc,hs⟩ := hcol
  exact side_threshold hκ hcap hDiam c hc x (hs (c x))

theorem high_governs_balanced {κ q : Cardinal.{u}} (hκ : κ.IsSingular)
    (h : HighInternalCover κ κ.ord.cof q) : BalancedCover κ q := by
  refine cofinalAt_of_coding (fun G : BalancedGuest κ => (⟨G.val,fun x =>
      balanced_threshold hκ G.val.property G.property.2.2.1.le G.property.2.2.2 x⟩ :
        HighGuest κ κ.ord.cof)) (fun H : CappedGraph κ => H.val)
    (fun _ _ hm => hm) q h

section Readback

variable (κ δ : Cardinal.{u}) (K : SimpleGraph V)

/-- A record is not assumed to come from the guest; its two principal
degrees are read in the original ambient host. -/
structure GradedRecord where
  left : V
  right : V
  neq : left ≠ right
  same : valency K left = valency K right
  below : valency K left < κ
  above : δ ≤ valency K left

theorem GradedRecord.ext' {a b : GradedRecord κ δ K} (ha : a.left = b.left) (hb : a.right = b.right) :
    a = b := by cases a; cases b; cases ha; cases hb; rfl

def GradedCert (a b : GradedRecord κ δ K) (s t : V) : Prop :=
  valency K s = δ ∧ valency K t = δ ∧
  K.Adj a.left s ∧ K.Adj s t ∧ K.Adj s b.left ∧ K.Adj t b.right ∧ K.Adj a.right t ∧
  (∀ x ∈ ({a.left,a.right,b.left,b.right} : Set V), s ≠ x ∧ t ≠ x)

theorem GradedCert.symm {a b : GradedRecord κ δ K} {s t : V} (h : GradedCert κ δ K a b s t) :
    GradedCert κ δ K b a s t := by
  rcases h with ⟨hs,ht,has,hst,hsb,htb,hat,hd⟩
  refine ⟨hs,ht,K.adj_symm hsb,hst,K.adj_symm has,K.adj_symm hat,K.adj_symm htb,?_⟩
  intro x hx
  apply hd x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
  tauto

def GradedAdj (a b : GradedRecord κ δ K) : Prop :=
  a.left ≠ b.left ∧ a.right ≠ b.right ∧ a.left ≠ b.right ∧ a.right ≠ b.left ∧
  K.Adj a.left b.right ∧ K.Adj b.left a.right ∧ ∃ s t, GradedCert κ δ K a b s t

def gradedReadout : SimpleGraph (GradedRecord κ δ K) where
  Adj := GradedAdj κ δ K
  symm := by
    constructor
    rintro a b ⟨hl,hr,hlr,hrl,hab,hba,s,t,hs⟩
    exact ⟨hl.symm,hr.symm,hrl.symm,hlr.symm,hba,hab,s,t,hs.symm κ δ K⟩
  loopless := by constructor; intro a h; exact h.1 rfl

abbrev WitnessNeighbors (a : V) := {s : K.neighborSet a // valency K s.val = δ}

abbrev Slots (a : GradedRecord κ δ K) :=
  Σ s : WitnessNeighbors δ K a.left,
    Σ t : WitnessNeighbors δ K s.val.val, K.neighborSet s.val.val × K.neighborSet t.val.val

def gradedSlots (a : GradedRecord κ δ K) : (gradedReadout κ δ K).neighborSet a ↪ Slots κ δ K a := by
  have H (b : (gradedReadout κ δ K).neighborSet a) : ∃ s t, GradedCert κ δ K a b.val s t :=
    (show GradedAdj κ δ K a b.val from b.property).2.2.2.2.2.2
  let s (b : (gradedReadout κ δ K).neighborSet a) := (H b).choose
  let t (b : (gradedReadout κ δ K).neighborSet a) := (H b).choose_spec.choose
  have h (b : (gradedReadout κ δ K).neighborSet a) : GradedCert κ δ K a b.val (s b) (t b) :=
    (H b).choose_spec.choose_spec
  refine ⟨fun b => ⟨⟨⟨s b,(h b).2.2.1⟩,(h b).1⟩,
                    ⟨⟨t b,(h b).2.2.2.1⟩,(h b).2.1⟩,
                    ⟨b.val.left,(h b).2.2.2.2.1⟩,⟨b.val.right,(h b).2.2.2.2.2.1⟩⟩,?_⟩
  intro b c hh
  exact Subtype.ext (GradedRecord.ext' κ δ K
    (congrArg (fun w : Slots κ δ K a => w.2.2.1.val) hh)
    (congrArg (fun w : Slots κ δ K a => w.2.2.2.val) hh))

theorem witnessNeighbors_le (a : V) :
    Cardinal.mk (WitnessNeighbors δ K a) ≤ valency K a :=
  Cardinal.mk_subtype_le _

theorem slots_le (hδ : ℵ₀ ≤ δ) (a : GradedRecord κ δ K) :
    Cardinal.mk (Slots κ δ K a) ≤ valency K a.left := by
  have inner (s : WitnessNeighbors δ K a.left) :
      Cardinal.mk (Σ t : WitnessNeighbors δ K s.val.val, K.neighborSet s.val.val ×
        K.neighborSet t.val.val) ≤ δ := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => δ) (fun t => ?_)).trans ?_
    · rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
      change valency K s.val.val * valency K t.val.val ≤ δ
      rw [s.property,t.property,Cardinal.mul_eq_self hδ]
    · rw [Cardinal.sum_const']
      exact (mul_le_mul' ((witnessNeighbors_le δ K _).trans_eq s.property) le_rfl).trans_eq
        (Cardinal.mul_eq_self hδ)
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ => δ) inner).trans ?_
  rw [Cardinal.sum_const']
  have hd := hδ.trans a.above
  exact (mul_le_mul' (witnessNeighbors_le δ K _) a.above).trans_eq (Cardinal.mul_eq_self hd)

theorem graded_valency_le (hδ : ℵ₀ ≤ δ) (a : GradedRecord κ δ K) :
    valency (gradedReadout κ δ K) a ≤ valency K a.left :=
  (Cardinal.mk_le_of_injective (gradedSlots κ δ K a).injective).trans (slots_le κ δ K hδ a)

theorem graded_card_le (hκ : ℵ₀ ≤ κ) (hK : Cardinal.mk V ≤ κ) :
    Cardinal.mk (GradedRecord κ δ K) ≤ κ := by
  calc
    _ ≤ Cardinal.mk (V × V) := Cardinal.mk_le_of_injective
      (f := fun a : GradedRecord κ δ K => (a.left,a.right))
      (fun _ _ h => GradedRecord.ext' κ δ K (congrArg Prod.fst h) (congrArg Prod.snd h))
    _ = Cardinal.mk V * Cardinal.mk V := by simp
    _ ≤ κ * κ := mul_le_mul' hK hK
    _ = κ := Cardinal.mul_eq_self hκ

def gradedHost {κ δ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hδ : ℵ₀ ≤ δ) (Y : GraphCode κ) :
    CappedGraph κ := by
  let G := gradedReadout κ δ Y.graph
  let hc := graded_card_le κ δ Y.graph hκ Y.cardVertsLe
  refine ⟨GraphCode.ofGraph G hc, fun x => ?_⟩
  let e := GraphCode.normalIso G hc
  rw [valency_iso e.symm]
  exact (graded_valency_le κ δ Y.graph hδ (e.symm x)).trans_lt (e.symm x).below

end Readback

section CumulativeFrame

variable {A : Type u} (G : SimpleGraph V) (allows : A → Payload G → Prop)

abbrev CSide := Payload G ⊕ A
abbrev CFrame := CSide (A := A) G ⊕ CSide (A := A) G

def cumCross : CSide (A := A) G → CSide (A := A) G → Prop
  | .inl (.inl x),.inl (.inl y) => G.Adj x y
  | .inl (.inl x),.inl (.inr e) => x ∈ e.val
  | .inl (.inr e),.inl (.inl y) => y ∈ e.val
  | .inl (.inr e),.inl (.inr f) => e = f
  | .inl x,.inr a => allows a x
  | .inr a,.inl x => allows a x
  | .inr _,.inr _ => True

theorem cumCross_symm {x y : CSide (A := A) G} (h : cumCross G allows x y) :
    cumCross G allows y x := by
  rcases x with ((x|e)|a) <;> rcases y with ((y|f)|b)
  · exact G.adj_symm h
  · exact h
  · exact h
  · exact h
  · exact h.symm
  all_goals exact h

def CumAdj : CFrame (A := A) G → CFrame (A := A) G → Prop
  | .inl x,.inr y => cumCross G allows x y
  | .inr y,.inl x => cumCross G allows x y
  | _,_ => False

def cumGraph : SimpleGraph (CFrame (A := A) G) where
  Adj := CumAdj G allows
  symm := by constructor; rintro (x|x) (y|y) h <;> exact h
  loopless := by constructor; rintro (x|x) h <;> exact h

def cLOld (x : V) : CFrame (A := A) G := .inl (.inl (.inl x))
def cROld (x : V) : CFrame (A := A) G := .inr (.inl (.inl x))
def cLTip (e : G.edgeSet) : CFrame (A := A) G := .inl (.inl (.inr e))
def cRTip (e : G.edgeSet) : CFrame (A := A) G := .inr (.inl (.inr e))
def cLAnchor (a : A) : CFrame (A := A) G := .inl (.inr a)
def cRAnchor (a : A) : CFrame (A := A) G := .inr (.inr a)

def cumSwap : cumGraph G allows ≃g cumGraph G allows where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · exact Iff.rfl
    · exact ⟨cumCross_symm G allows,cumCross_symm G allows⟩
    · exact ⟨cumCross_symm G allows,cumCross_symm G allows⟩
    · exact Iff.rfl

abbrev Allowed (x : Payload G) := {a : A // allows a x}

theorem cumPrincipalNeighbors (x : V) (y : CFrame (A := A) G) :
    (cumGraph G allows).Adj (cLOld G x) y ↔
      (∃ a : G.neighborSet x, y = cROld G a.val) ∨
      (∃ e : {e : G.edgeSet // x ∈ e.val}, y = cRTip G e.val) ∨
      (∃ j : Allowed G allows (.inl x), y = cRAnchor G j.val) := by
  rcases y with (((y|e)|a)|((y|e)|a)) <;> simp [cumGraph,CumAdj,cumCross,cLOld,cROld,cRTip,cRAnchor]

def cumPrincipalStar (x : V) :
    ((G.neighborSet x ⊕ {e : G.edgeSet // x ∈ e.val}) ⊕ Allowed G allows (.inl x)) ≃
      (cumGraph G allows).neighborSet (cLOld G x) := by
  apply Equiv.ofBijective
    (fun s => match s with
      | .inl (.inl y) => ⟨cROld G y.val,y.property⟩
      | .inl (.inr e) => ⟨cRTip G e.val,e.property⟩
      | .inr a => ⟨cRAnchor G a.val,a.property⟩)
  constructor
  · rintro ((a|a)|a) ((b|b)|b) h
    all_goals
      have hh := congrArg (fun z : (cumGraph G allows).neighborSet (cLOld G x) => z.val) h
      simp only [cROld,cRTip,cRAnchor,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq] at hh
    · exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext hh))
    · exact congrArg Sum.inl (congrArg Sum.inr (Subtype.ext hh))
    · exact congrArg Sum.inr (Subtype.ext hh)
  · rintro ⟨y,hy⟩
    rcases (cumPrincipalNeighbors G allows x y).mp hy with ⟨a,rfl⟩|⟨e,rfl⟩|⟨j,rfl⟩
    · exact ⟨.inl (.inl a),rfl⟩
    · exact ⟨.inl (.inr e),rfl⟩
    · exact ⟨.inr j,rfl⟩

theorem cumPrincipal_valency (x : V) :
    valency (cumGraph G allows) (cLOld G x) =
      valency G x + valency G x + Cardinal.mk (Allowed G allows (.inl x)) := by
  rw [valency, ← Cardinal.mk_congr (cumPrincipalStar G allows x)]
  simp [Cardinal.mk_sum,Cardinal.mk_congr (incidentEquiv G x),valency]

theorem cumPrincipal_valency_right (x : V) :
    valency (cumGraph G allows) (cROld G x) =
      valency G x + valency G x + Cardinal.mk (Allowed G allows (.inl x)) :=
  (valency_iso (cumSwap G allows) (cLOld G x)).symm.trans (cumPrincipal_valency G allows x)

theorem cumTipNeighbors (e : G.edgeSet) (y : CFrame (A := A) G) :
    (cumGraph G allows).Adj (cRTip G e) y ↔
      y = cLOld G (EdgeOrientation.left e) ∨ y = cLOld G (EdgeOrientation.right e) ∨
        y = cLTip G e ∨ ∃ j : Allowed G allows (.inr e), y = cLAnchor G j.val := by
  rcases y with (((y|f)|a)|((y|f)|a))
  · have hy : y ∈ e.val ↔ y = EdgeOrientation.left e ∨ y = EdgeOrientation.right e := by
      rw [EdgeOrientation.represent e,Sym2.mem_iff]
    simpa [cumGraph,CumAdj,cumCross,cRTip,cLOld,cLTip,cLAnchor] using hy
  · simp [cumGraph,CumAdj,cumCross,cRTip,cLOld,cLTip,cLAnchor]
  · simp [cumGraph,CumAdj,cumCross,cRTip,cLOld,cLTip,cLAnchor]
  all_goals simp [cumGraph,CumAdj,cRTip,cLOld,cLTip,cLAnchor]

def tipItem (e : G.edgeSet) (i : Fin 3) : CFrame (A := A) G :=
  if i = 0 then cLOld G (EdgeOrientation.left e)
  else if i = 1 then cLOld G (EdgeOrientation.right e)
  else cLTip G e

theorem tipItem_adj (e : G.edgeSet) (i : Fin 3) :
    (cumGraph G allows).Adj (cRTip G e) (tipItem G e i) := by
  apply (cumTipNeighbors G allows e _).mpr
  fin_cases i <;> simp [tipItem]

def cumTipStar (e : G.edgeSet) :
    (ULift.{u} (Fin 3) ⊕ Allowed G allows (.inr e)) ≃
      (cumGraph G allows).neighborSet (cRTip G e) := by
  apply Equiv.ofBijective (fun a => match a with
    | .inl i => ⟨tipItem G e i.down,tipItem_adj G allows e i.down⟩
    | .inr a => ⟨cLAnchor G a.val,a.property⟩)
  constructor
  · rintro (i|i) (j|j) h
    · obtain ⟨i⟩ := i
      obtain ⟨j⟩ := j
      have he := congrArg (fun x : (cumGraph G allows).neighborSet (cRTip G e) => x.val) h
      change tipItem G e i = tipItem G e j at he
      fin_cases i <;> fin_cases j <;> simp [tipItem,cLOld,cLTip,EdgeOrientation.ne e,(EdgeOrientation.ne e).symm] at *
    · obtain ⟨i⟩ := i
      have he := congrArg (fun x : (cumGraph G allows).neighborSet (cRTip G e) => x.val) h
      change tipItem G e i = cLAnchor G j.val at he
      fin_cases i <;> simp [tipItem,cLOld,cLTip,cLAnchor] at he
    · obtain ⟨j⟩ := j
      have he := congrArg (fun x : (cumGraph G allows).neighborSet (cRTip G e) => x.val) h
      change cLAnchor G i.val = tipItem G e j at he
      fin_cases j <;> simp [tipItem,cLOld,cLTip,cLAnchor] at he
    · have he := congrArg (fun x : (cumGraph G allows).neighborSet (cRTip G e) => x.val) h
      exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (Sum.inl.inj he)))
  · rintro ⟨y,hy⟩
    rcases (cumTipNeighbors G allows e y).mp hy with rfl|rfl|rfl|⟨a,rfl⟩
    · exact ⟨.inl (ULift.up 0),by apply Subtype.ext; simp [tipItem]⟩
    · exact ⟨.inl (ULift.up 1),by apply Subtype.ext; simp [tipItem]⟩
    · exact ⟨.inl (ULift.up 2),by apply Subtype.ext; simp [tipItem]⟩
    · exact ⟨.inr a,rfl⟩

theorem cumTip_valency (e : G.edgeSet) :
    valency (cumGraph G allows) (cRTip G e) =
      3 + Cardinal.mk (Allowed G allows (.inr e)) := by
  rw [valency, ← Cardinal.mk_congr (cumTipStar G allows e)]
  simp

theorem cumTip_valency_left (e : G.edgeSet) :
    valency (cumGraph G allows) (cLTip G e) =
      3 + Cardinal.mk (Allowed G allows (.inr e)) :=
  (valency_iso (cumSwap G allows) (cLTip G e)).trans (cumTip_valency G allows e)

def cumAnchorStar (a : A) :
    (A ⊕ {x : Payload G // allows a x}) ≃
      (cumGraph G allows).neighborSet (cLAnchor G a) := by
  apply Equiv.ofBijective (fun p => match p with
    | .inl b => ⟨cRAnchor G b,trivial⟩
    | .inr x => ⟨.inr (.inl x.val),by rcases x with ⟨(x|e),h⟩ <;> exact h⟩)
  constructor
  · rintro (y|y) (z|z) h
    all_goals
      have hh := congrArg (fun x : (cumGraph G allows).neighborSet (cLAnchor G a) => x.val) h
      simp only [cRAnchor,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq] at hh
    · exact congrArg Sum.inl hh
    · exact congrArg Sum.inr (Subtype.ext hh)
  · rintro ⟨((x|b)|(x|b)),h⟩
    · exact h.elim
    · exact h.elim
    · have hc : allows a x := by cases x <;> exact h
      exact ⟨.inr ⟨x,hc⟩,rfl⟩
    · exact ⟨.inl b,rfl⟩

theorem cumAnchor_valency (a : A) :
    valency (cumGraph G allows) (cLAnchor G a) =
      Cardinal.mk A + Cardinal.mk {x : Payload G // allows a x} := by
  rw [valency,← Cardinal.mk_congr (cumAnchorStar G allows a)]
  simp

theorem cumAnchor_valency_right (a : A) :
    valency (cumGraph G allows) (cRAnchor G a) =
      Cardinal.mk A + Cardinal.mk {x : Payload G // allows a x} :=
  (valency_iso (cumSwap G allows) (cLAnchor G a)).symm.trans (cumAnchor_valency G allows a)

variable {δ κ : Cardinal.{u}}
variable (hδ : ℵ₀ ≤ δ) (ha : Cardinal.mk A = δ)
variable (hAllowed : ∀ x, Cardinal.mk (Allowed G allows x) = δ)
variable (hHigh : ∀ x, δ ≤ valency G x)

include hδ hAllowed hHigh in
theorem cumOld_exact (x : V) : valency (cumGraph G allows) (cLOld G x) = valency G x := by
  have hinf := hδ.trans (hHigh x)
  rw [cumPrincipal_valency G allows,hAllowed,Cardinal.add_eq_self hinf,Cardinal.add_eq_max hinf,
    max_eq_left (hHigh x)]

include hδ hAllowed hHigh in
theorem cumOld_exact_right (x : V) : valency (cumGraph G allows) (cROld G x) = valency G x :=
  (valency_iso (cumSwap G allows) (cLOld G x)).symm.trans (cumOld_exact G allows hδ hAllowed hHigh x)

include hδ hAllowed in
theorem cumTip_exact (e : G.edgeSet) : valency (cumGraph G allows) (cRTip G e) = δ := by
  rw [cumTip_valency G allows,hAllowed,Cardinal.add_eq_max' hδ,max_eq_right]
  exact (Cardinal.natCast_lt_aleph0 (n := 3)).le.trans hδ

include hδ hAllowed in
theorem cumTip_exact_left (e : G.edgeSet) : valency (cumGraph G allows) (cLTip G e) = δ :=
  (valency_iso (cumSwap G allows) (cLTip G e)).trans (cumTip_exact G allows hδ hAllowed e)

include hδ ha hAllowed hHigh in
theorem cum_cap (hδκ : δ < κ) (hG : ∀ x, valency G x < κ)
    (hSmall : ∀ j, Cardinal.mk {x : Payload G // allows j x} < κ)
    (x : CFrame (A := A) G) : valency (cumGraph G allows) x < κ := by
  rcases x with (((x|e)|j)|((x|e)|j))
  · exact (cumOld_exact G allows hδ hAllowed hHigh x).trans_lt (hG x)
  · exact (cumTip_exact_left G allows hδ hAllowed e).trans_lt hδκ
  · change valency (cumGraph G allows) (cLAnchor G j) < κ
    rw [cumAnchor_valency G allows,ha]
    exact Cardinal.add_lt_of_lt (hδ.trans hδκ.le) hδκ (hSmall j)
  · exact (cumOld_exact_right G allows hδ hAllowed hHigh x).trans_lt (hG x)
  · exact (cumTip_exact G allows hδ hAllowed e).trans_lt hδκ
  · change valency (cumGraph G allows) (cRAnchor G j) < κ
    rw [cumAnchor_valency_right G allows,ha]
    exact Cardinal.add_lt_of_lt (hδ.trans hδκ.le) hδκ (hSmall j)

theorem side_size (hκ : ℵ₀ ≤ κ) (hA : Cardinal.mk A ≤ κ) (hV : Cardinal.mk V = κ) :
    Cardinal.mk (CSide (A := A) G) = κ := by
  have h : Cardinal.mk (Payload G) ≤ κ := payload_card G hκ hV.le
  have hh : Cardinal.mk V ≤ Cardinal.mk (CSide (A := A) G) :=
    Cardinal.mk_le_of_injective (f := fun x : V => (.inl (.inl x) : CSide (A := A) G))
      (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))
  apply le_antisymm _ (hV ▸ hh)
  simp only [CSide,Cardinal.mk_sum,Cardinal.lift_id]
  exact (add_le_add h hA).trans_eq (Cardinal.add_eq_self hκ)

theorem cum_size (hκ : ℵ₀ ≤ κ) (hA : Cardinal.mk A ≤ κ) (hV : Cardinal.mk V = κ) :
    Cardinal.mk (CFrame (A := A) G) = κ := by
  change Cardinal.mk (CSide (A := A) G ⊕ CSide (A := A) G) = κ
  simp only [Cardinal.mk_sum,Cardinal.lift_id,side_size G hκ hA hV,Cardinal.add_eq_self hκ]

def cumColor : CFrame (A := A) G → Bool
  | .inl _ => false
  | .inr _ => true

def cum_color_equiv (b : Bool) :
    CSide (A := A) G ≃ {x : CFrame (A := A) G // cumColor G x = b} := by
  cases b
  · apply Equiv.ofBijective (fun x => ⟨Sum.inl x,rfl⟩)
    refine ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h),?_⟩
    rintro ⟨(y|y),hy⟩
    · exact ⟨y,rfl⟩
    · contradiction
  · apply Equiv.ofBijective (fun x => ⟨Sum.inr x,rfl⟩)
    refine ⟨fun _ _ h => Sum.inr.inj (congrArg Subtype.val h),?_⟩
    rintro ⟨(y|y),hy⟩
    · contradiction
    · exact ⟨y,rfl⟩

theorem cum_color (hκ : ℵ₀ ≤ κ) (hA : Cardinal.mk A ≤ κ) (hV : Cardinal.mk V = κ) :
    BalancedColor κ (cumGraph G allows) := by
  refine ⟨cumColor G,?_,fun b => (Cardinal.mk_congr (cum_color_equiv (A := A) G b)).symm.trans
    (side_size G hκ hA hV)⟩
  rintro (x|x) (y|y) h
  · exact h.elim
  · change false ≠ true; decide
  · change true ≠ false; decide
  · exact h.elim

theorem cumCross_payload_anchor (x : Payload G) (a : A) :
    cumCross G allows (.inl x) (.inr a) ↔ allows a x := by
  cases x <;> rfl

theorem common_cum_anchor (ha : Nonempty A) (hc : ∀ x y, ∃ a, allows a x ∧ allows a y)
    (x y : CSide (A := A) G) :
    ∃ a : A, cumCross G allows x (.inr a) ∧ cumCross G allows y (.inr a) := by
  rcases x with (x|x) <;> rcases y with (y|y)
  · obtain ⟨a,h₁,h₂⟩ := hc x y
    exact ⟨a,(cumCross_payload_anchor G allows x a).mpr h₁,(cumCross_payload_anchor G allows y a).mpr h₂⟩
  · obtain ⟨a,h,_⟩ := hc x x
    exact ⟨a,(cumCross_payload_anchor G allows x a).mpr h,trivial⟩
  · obtain ⟨a,h,_⟩ := hc y y
    exact ⟨a,trivial,(cumCross_payload_anchor G allows y a).mpr h⟩
  · exact ⟨Classical.choice ha,trivial,trivial⟩

theorem cum_edist (ha : Nonempty A) (hc : ∀ x y, ∃ a, allows a x ∧ allows a y)
    (x y : CFrame (A := A) G) : (cumGraph G allows).edist x y ≤ 3 := by
  let K := cumGraph G allows
  have hsame (x y : CSide (A := A) G) : K.edist (.inl x) (.inl y) ≤ 3 := by
    obtain ⟨a,ha,hb⟩ := common_cum_anchor G allows ha hc x y
    have hx : K.Adj (.inl x) (cRAnchor G a) := ha
    have hy : K.Adj (cRAnchor G a) (.inl y) := hb
    let w : K.Walk (.inl x) (.inl y) := .cons hx (.cons hy .nil)
    exact w.edist_le.trans (by simp [w,SimpleGraph.Walk.length]; decide)
  have hcross (x y : CSide (A := A) G) : K.edist (.inl x) (.inr y) ≤ 3 := by
    obtain ⟨a,ha,_⟩ := common_cum_anchor G allows ha hc x x
    obtain ⟨b,hb,_⟩ := common_cum_anchor G allows ‹Nonempty A› hc y y
    have hx : K.Adj (.inl x) (cRAnchor G a) := ha
    have hy : K.Adj (cLAnchor G b) (.inr y) := cumCross_symm G allows hb
    let w : K.Walk (.inl x) (.inr y) := .cons hx
      (.cons (v := cLAnchor G b) trivial (.cons hy .nil))
    exact w.edist_le.trans (by simp [w,SimpleGraph.Walk.length])
  rcases x with (x|x) <;> rcases y with (y|y)
  · exact hsame x y
  · exact hcross x y
  · rw [SimpleGraph.edist_comm]; exact hcross y x
  · exact (preservesEDist_of_iso (cumSwap G allows) (Sum.inl x) (Sum.inl y)) ▸ hsame x y

theorem cum_ediam (hV : Cardinal.mk V = κ)
    (ha : Nonempty A) (hc : ∀ x y, ∃ a, allows a x ∧ allows a y)
    (hcap : ∀ z, valency (cumGraph G allows) z < κ) : (cumGraph G allows).ediam = 3 := by
  let K := cumGraph G allows
  apply le_antisymm (K.ediam_le_iff.mpr (cum_edist G allows ha hc))
  let v := cLAnchor G (Classical.choice ha)
  have hn : ∃ y : V, ¬ K.Adj v (cROld G y) := by
    by_contra! h
    have hle : Cardinal.mk V ≤ valency K v :=
      Cardinal.mk_le_of_injective (f := fun y => (⟨cROld G y,h y⟩ : K.neighborSet v))
        (fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h))))
    exact (hcap v).not_ge (hV ▸ hle)
  obtain ⟨y,hy⟩ := hn
  have hno : K.commonNeighbors v (cROld G y) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro (x|x) ⟨hv,hy⟩
    · exact hv
    · exact hy
  have h : 2 < K.edist v (cROld G y) := SimpleGraph.two_lt_edist_iff.mpr
    ⟨by simp [v,cLAnchor,cROld],hy,hno⟩
  exact (enat_next (n := 2) h).trans SimpleGraph.edist_le_ediam

variable {W : Type u} {H : SimpleGraph W}
variable (f : cumGraph G allows ↪g H) (hf : PreservesValency (cumGraph G allows) H f)
variable (hBelow : ∀ x, valency G x < κ)

def cumRecord (x : V) : GradedRecord κ δ H where
  left := f (cLOld G x)
  right := f (cROld G x)
  neq := by intro h; have hh := f.injective h; simp [cLOld,cROld] at hh
  same := ((hf _).symm.trans (cumOld_exact G allows hδ hAllowed hHigh x)).trans
    ((hf _).symm.trans (cumOld_exact_right G allows hδ hAllowed hHigh x)).symm
  below := ((hf _).symm.trans (cumOld_exact G allows hδ hAllowed hHigh x)).trans_lt (hBelow x)
  above := (hHigh x).trans_eq ((cumOld_exact G allows hδ hAllowed hHigh x).symm.trans (hf _))

include hf hδ hAllowed hHigh hBelow in
theorem cum_cert {x y : V} (hxy : G.Adj x y) :
    ∃ s t, GradedCert κ δ H (cumRecord G allows hδ hAllowed hHigh f hf hBelow x)
      (cumRecord G allows hδ hAllowed hHigh f hf hBelow y) s t := by
  let e : G.edgeSet := ⟨s(x,y),by simpa using hxy⟩
  have hl : x ∈ e.val := by simp [e]
  have hr : y ∈ e.val := by simp [e]
  refine ⟨f (cRTip G e),f (cLTip G e),
    (hf _).symm.trans (cumTip_exact G allows hδ hAllowed e),
    (hf _).symm.trans (cumTip_exact_left G allows hδ hAllowed e),
    f.toHom.map_adj (show (cumGraph G allows).Adj (cLOld G x) (cRTip G e) from hl),
    f.toHom.map_adj (show (cumGraph G allows).Adj (cRTip G e) (cLTip G e) from rfl),
    f.toHom.map_adj (show (cumGraph G allows).Adj (cRTip G e) (cLOld G y) from hr),
    f.toHom.map_adj (show (cumGraph G allows).Adj (cLTip G e) (cROld G y) from hr),
    f.toHom.map_adj (show (cumGraph G allows).Adj (cROld G x) (cLTip G e) from hl),?_⟩
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,cumRecord] at hz
  rcases hz with rfl|rfl|rfl|rfl <;>
    simp [f.injective.eq_iff,cRTip,cLTip,cLOld,cROld]

def cum_read : G ↪g gradedReadout κ δ H where
  toFun := cumRecord G allows hδ hAllowed hHigh f hf hBelow
  inj' := by
    intro x y h
    exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (f.injective (congrArg GradedRecord.left h))))
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      exact f.map_adj_iff.mp h.2.2.2.2.1
    · intro h
      have hl : f (cLOld G x) ≠ f (cLOld G y) := fun he =>
        h.ne (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (f.injective he))))
      have hr : f (cROld G x) ≠ f (cROld G y) := fun he =>
        h.ne (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (f.injective he))))
      have hD (a b : V) : f (cLOld G a) ≠ f (cROld G b) := by
        intro h
        have hh := f.injective h
        simp [cLOld,cROld] at hh
      exact ⟨hl,hr,hD _ _,(hD _ _).symm,f.toHom.map_adj
        (show (cumGraph G allows).Adj (cLOld G x) (cROld G y) from h),f.toHom.map_adj
        (show (cumGraph G allows).Adj (cLOld G y) (cROld G x) from h.symm),
        cum_cert G allows hδ hAllowed hHigh f hf hBelow h⟩

theorem cum_read_valency :
    PreservesValency G (gradedReadout κ δ H) (cum_read G allows hδ hAllowed hHigh f hf hBelow) := by
  intro x
  let e := cum_read G allows hδ hAllowed hHigh f hf hBelow
  apply le_antisymm
  · exact Cardinal.mk_le_of_injective
      (f := fun a : G.neighborSet x => (⟨e a.val,e.toHom.map_adj a.property⟩ :
        (gradedReadout κ δ H).neighborSet (e x)))
      (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
  · exact (graded_valency_le κ δ H hδ (e x)).trans_eq
      ((hf _).symm.trans (cumOld_exact G allows hδ hAllowed hHigh x))

end CumulativeFrame

theorem cof_infinite {κ : Cardinal.{u}} (hκ : κ.IsSingular) : ℵ₀ ≤ κ.ord.cof :=
  Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hκ.aleph0_le))

/-- Each cofinal anchor is repeated δ times. A single anchor meets
fewer than κ payloads, while each payload meets exactly δ anchors. -/
theorem cumulative_bank {X : Type u} {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hX : Cardinal.mk X ≤ κ) :
    ∃ (A : Type u) (allows : A → X → Prop),
      Nonempty A ∧ Cardinal.mk A = κ.ord.cof ∧
      (∀ a, Cardinal.mk {x : X // allows a x} < κ) ∧
      (∀ x, Cardinal.mk {a : A // allows a x} = κ.ord.cof) ∧
      ∀ x y, ∃ a, allows a x ∧ allows a y := by
  classical
  let δ := κ.ord.cof
  let C := κ.ord.ToType
  have hC : Cardinal.mk C = κ := Cardinal.mk_ord_toType κ
  obtain ⟨J,hJ,hJsize⟩ := Order.exists_cof_eq C
  have hjδ : Cardinal.mk J = δ := hJsize.trans (Ordinal.cof_toType κ.ord)
  have hδ := cof_infinite hκ
  let A := J × δ.out
  have hAc : Cardinal.mk A = δ := by
    change Cardinal.mk (J × δ.out) = δ
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,hjδ,Cardinal.mk_out]
    exact Cardinal.mul_eq_self hδ
  have hAN : Nonempty A := Cardinal.mk_ne_zero_iff.mp (hAc.trans_ne (Cardinal.aleph0_pos.trans_le hδ).ne.symm)
  let f : X ↪ C := Classical.choice ((Cardinal.le_def _ _).mp (hX.trans_eq hC.symm))
  let allows (a : A) (x : X) := f x ≤ a.1.val
  refine ⟨A,allows,hAN,hAc,?_,?_,?_⟩
  · intro a
    have hI : Cardinal.mk (Set.Iic a.1.val) < κ := by
      have ho : Cardinal.mk (Set.Iic a.1.val) < Cardinal.mk C :=
        Cardinal.mk_Iic_lt a.1.val (by rw [hC,Ordinal.type_toType]) (hC.symm ▸ hκ.aleph0_le)
      exact ho.trans_eq hC
    exact (Cardinal.mk_le_of_injective
      (f := fun x : {x : X // allows a x} => (⟨f x.val,x.property⟩ : Set.Iic a.1.val))
      (fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h)))).trans_lt hI
  · intro x
    obtain ⟨j,hj,hx⟩ := hJ (f x)
    apply le_antisymm ((Cardinal.mk_subtype_le _).trans_eq hAc)
    rw [← Cardinal.mk_out δ]
    exact Cardinal.mk_le_of_injective
      (f := fun v : δ.out => (⟨(⟨j,hj⟩,v),hx⟩ : {a : A // allows a x}))
      (fun _ _ h => congrArg (fun a : {a : A // allows a x} => a.val.2) h)
  · intro x y
    obtain ⟨j,hj,hmax⟩ := hJ (max (f x) (f y))
    let k : δ.out := Classical.choice (show Nonempty δ.out from
      Cardinal.mk_ne_zero_iff.mp ((Cardinal.mk_out δ).trans_ne (Cardinal.aleph0_pos.trans_le hδ).ne.symm))
    exact ⟨(⟨j,hj⟩,k),(le_max_left _ _).trans hmax,(le_max_right _ _).trans hmax⟩

section RegularPadding

variable (κ δ : Cardinal.{u}) (G : SimpleGraph V)
abbrev HighPad := V ⊕ (κ.out × δ.out)

def highPadAdj : HighPad (V := V) κ δ → HighPad (V := V) κ δ → Prop
  | .inl x,.inl y => G.Adj x y
  | .inr (i,x),.inr (j,y) => i = j ∧ x ≠ y
  | _,_ => False

def highPadGraph : SimpleGraph (HighPad (V := V) κ δ) where
  Adj := highPadAdj κ δ G
  symm := by
    constructor
    rintro (x|⟨i,x⟩) (y|⟨j,y⟩) h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
  loopless := by
    constructor
    rintro (x|⟨i,x⟩) h
    · exact G.loopless.irrefl _ h
    · exact h.2 rfl

def highPadIn : G ↪g highPadGraph κ δ G :=
  { toFun := Sum.inl, inj' := fun _ _ h => Sum.inl.inj h, map_rel_iff' := Iff.rfl }

def highPadOldStar (x : V) : G.neighborSet x ≃ (highPadGraph κ δ G).neighborSet (Sum.inl x) :=
  Equiv.ofBijective (fun y => ⟨Sum.inl y.val,y.property⟩)
    ⟨fun _ _ he => Subtype.ext (Sum.inl.inj (congrArg Subtype.val he)),by
      rintro ⟨(y|y),hy⟩
      · exact ⟨⟨y,hy⟩,rfl⟩
      · exact hy.elim⟩

theorem highPadIn_valency : PreservesValency G (highPadGraph κ δ G) (highPadIn κ δ G) :=
  fun x => Cardinal.mk_congr (highPadOldStar κ δ G x)

def highPadNewStar (i : κ.out) (x : δ.out) :
    {y : δ.out // x ≠ y} ≃ (highPadGraph κ δ G).neighborSet (Sum.inr (i,x)) :=
  Equiv.ofBijective (fun y => ⟨Sum.inr (i,y.val),rfl,y.property⟩)
    ⟨fun _ _ he => Subtype.ext (congrArg Prod.snd (Sum.inr.inj (congrArg Subtype.val he))),by
      rintro ⟨(y|⟨j,y⟩),hy⟩
      · exact hy.elim
      · have hj : i = j := hy.1
        subst j
        exact ⟨⟨y,hy.2⟩,rfl⟩⟩

theorem high_pad_new_deg (hδ : ℵ₀ ≤ δ) (i : κ.out) (x : δ.out) :
    valency (highPadGraph κ δ G) (Sum.inr (i,x)) = δ := by
  have hI : Infinite δ.out := Cardinal.aleph0_le_mk_iff.mp ((Cardinal.mk_out δ).symm ▸ hδ)
  have he : {y : δ.out // x ≠ y} ≃ ({x}ᶜ : Set δ.out) :=
    Equiv.subtypeEquivRight (fun y => by simp [ne_comm])
  rw [valency,← Cardinal.mk_congr (highPadNewStar κ δ G i x),Cardinal.mk_congr he]
  have hs : Cardinal.mk ({x} : Set δ.out) < Cardinal.mk δ.out := by
    rw [Cardinal.mk_singleton,Cardinal.mk_out]
    exact Cardinal.one_lt_aleph0.trans_le hδ
  rw [Cardinal.mk_compl_of_infinite {x} hs,Cardinal.mk_out]

theorem high_pad_size (hδ : ℵ₀ ≤ δ) (hδκ : δ ≤ κ) (hG : Cardinal.mk V ≤ κ) :
    Cardinal.mk (HighPad (V := V) κ δ) = κ := by
  have hκ := hδ.trans hδκ
  simp only [HighPad,Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_out]
  rw [Cardinal.mul_eq_max hκ hδ,max_eq_left hδκ,Cardinal.add_eq_max' hκ,max_eq_right hG]

end RegularPadding

theorem cumulative_pack {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (X : HighGuest κ κ.ord.cof) :
    ∃ T : BalancedGuest κ, ∀ H : GraphCode κ, UnrootedValMode false T.val.val H →
      UnrootedValMode false X.val.val (gradedHost hκ.aleph0_le (cof_infinite hκ) H).val := by
  let δ := κ.ord.cof
  have hδ := cof_infinite hκ
  have hdκ := hκ.cof_ord_lt
  let G := X.val.val.graph
  let K := highPadGraph κ δ G
  have hK : Cardinal.mk (HighPad (V := X.val.val.verts) κ δ) = κ :=
    high_pad_size κ δ hδ hdκ.le X.val.val.cardVertsLe
  have hhigh (v : HighPad (V := X.val.val.verts) κ δ) : δ ≤ valency K v := by
    rcases v with (v|⟨i,z⟩)
    · exact (X.property v).trans_eq (highPadIn_valency κ δ G v)
    · exact (high_pad_new_deg κ δ G hδ i z).ge
  have hBelow (v : HighPad (V := X.val.val.verts) κ δ) : valency K v < κ := by
    rcases v with (v|⟨i,z⟩)
    · exact (highPadIn_valency κ δ G v).symm.trans_lt (X.val.property v)
    · exact (high_pad_new_deg κ δ G hδ i z).trans_lt hdκ
  obtain ⟨A,allows,hAN,hA,hab,hAllowed,hJoint⟩ :=
    cumulative_bank hκ (payload_card K hκ.aleph0_le hK.le)
  let F := cumGraph K allows
  have hF : Cardinal.mk (CFrame (A := A) K) = κ :=
    cum_size K hκ.aleph0_le (hA.trans_le hdκ.le) hK
  have hcap := cum_cap K allows hδ hA hAllowed hhigh hdκ hBelow hab
  have hDiam := cum_ediam K allows hK hAN hJoint hcap
  have hConn : F.Connected := by
    have : Nonempty (CFrame (A := A) K) := ⟨cLAnchor K (Classical.choice hAN)⟩
    exact F.connected_of_ediam_ne_top (hDiam.trans_ne (by decide))
  have hColor := cum_color K allows hκ.aleph0_le (hA.trans_le hdκ.le) hK
  let T := GraphCode.ofGraph F hF.le
  let e : F ≃g T.graph := GraphCode.normalIso F hF.le
  have hTcap (x : T.verts) : valency T.graph x < κ := by
    rw [valency_iso e.symm]; exact hcap _
  refine ⟨⟨⟨T,hTcap⟩,(Cardinal.mk_congr e.toEquiv).symm.trans hF,
    SimpleGraph.Connected.map e.toHom e.surjective hConn,?_,?_⟩,?_⟩
  · have he : T.graph.ediam = F.ediam := by
      rw [SimpleGraph.ediam_eq_iSup_iSup_edist,SimpleGraph.ediam_eq_iSup_iSup_edist,
        ← e.surjective.iSup_comp (fun x => ⨆ y, T.graph.edist x y)]
      apply iSup_congr
      intro x
      rw [← e.surjective.iSup_comp (T.graph.edist (e x))]
      exact iSup_congr (iso_edist e x)
    exact he.trans hDiam
  · obtain ⟨c,hc,hcb⟩ := hColor
    refine ⟨c ∘ e.symm,fun x y hxy => hc _ _ (e.symm.toHom.map_adj hxy),fun j => ?_⟩
    have he : {x : CFrame (A := A) K // c x = j} ≃
        {x : T.verts // (c ∘ e.symm) x = j} :=
      Equiv.subtypeEquiv e.toEquiv (fun x => by simp [Function.comp])
    exact (Cardinal.mk_congr he).symm.trans (hcb j)
  · rintro H ⟨f,hf,_⟩
    let g : F ↪g H.graph := f.comp e.toEmbedding
    have hg : PreservesValency F H.graph g := fun x => (valency_iso e x).trans (hf (e x))
    let f₀ := highPadIn κ δ G
    let f₁ := cum_read K allows hδ hAllowed hhigh g hg hBelow
    let er := GraphCode.normalIso (gradedReadout κ δ H.graph)
      (graded_card_le κ δ H.graph hκ.aleph0_le H.cardVertsLe)
    refine ⟨er.toEmbedding.comp (f₁.comp f₀),fun x => ?_,fun hn => Bool.noConfusion hn⟩
    exact (highPadIn_valency κ δ G x).trans
      ((cum_read_valency K allows hδ hAllowed hhigh g hg hBelow (f₀ x)).trans (valency_iso er _))

theorem balanced_governs_high {κ q : Cardinal.{u}} (hκ : κ.IsSingular)
    (h : BalancedCover κ q) : HighInternalCover κ κ.ord.cof q :=
  cofinalAt_of_coding (fun X : HighGuest κ κ.ord.cof => (cumulative_pack hκ X).choose)
    (gradedHost hκ.aleph0_le (cof_infinite hκ))
    (fun X H he => (cumulative_pack hκ X).choose_spec H he) q h

/-- First, unconditional equality in Theorem 17.6.3; equality is at
every family budget, with arbitrary size-κ hosts on the balanced side. -/
theorem balanced_iff_high {κ : Cardinal.{u}} (hκ : κ.IsSingular) (q : Cardinal.{u}) :
    BalancedCover κ q ↔ HighInternalCover κ κ.ord.cof q :=
  ⟨balanced_governs_high hκ,high_governs_balanced hκ⟩

abbrev BipGuest (κ : Cardinal.{u}) := {G : CappedGraph κ //
  Cardinal.mk G.val.verts = κ ∧ G.val.graph.Connected ∧ G.val.graph.ediam = 3 ∧
  ∃ c : G.val.verts → Bool, ∀ x y, G.val.graph.Adj x y → c x ≠ c y}

def BipCover (κ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : BipGuest κ) (H : GraphCode κ) => UnrootedValMode false G.val.val H) q

theorem bip_cover_restrict_balanced {κ q : Cardinal.{u}} (h : BipCover κ q) : BalancedCover κ q :=
  cofinalAt_of_coding
    (fun G : BalancedGuest κ => (⟨G.val,G.property.1,G.property.2.1,G.property.2.2.1,
      ⟨G.property.2.2.2.choose,G.property.2.2.2.choose_spec.1⟩⟩ : BipGuest κ))
    id (fun _ _ h => h) q h

def LowIndependent (G : SimpleGraph V) (δ : Cardinal.{u}) : Prop :=
  ∀ x y, G.Adj x y → valency G x < δ → valency G y < δ → False

theorem large_side {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (c : V → Bool) (hV : Cardinal.mk V = κ) :
    ∃ b : Bool, Cardinal.mk {x : V // c x = b} = κ := by
  classical
  let L := {x : V // c x = false}
  let R := {x : V // c x = true}
  let e : L ⊕ R ≃ V := Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) (by
    constructor
    · rintro (a|a) (b|b) h <;> change _ = _ at h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (Bool.false_ne_true (a.property.symm.trans ((congrArg c h).trans b.property))).elim
      · exact (Bool.false_ne_true ((a.property.symm.trans ((congrArg c h).trans b.property)).symm)).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro y
      cases h : c y
      · exact ⟨Sum.inl ⟨y,h⟩,rfl⟩
      · exact ⟨Sum.inr ⟨y,h⟩,rfl⟩)
  have hL : Cardinal.mk L ≤ κ := (Cardinal.mk_subtype_le _).trans_eq hV
  have hR : Cardinal.mk R ≤ κ := (Cardinal.mk_subtype_le _).trans_eq hV
  by_contra! h
  have hv := (Cardinal.mk_congr e).trans hV
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id] at hv
  exact (Cardinal.add_lt_of_lt hκ (lt_of_le_of_ne hL (h false))
    (lt_of_le_of_ne hR (h true))).ne hv

theorem bip_low_independent {κ : Cardinal.{u}} (hκ : κ.IsSingular) (G : BipGuest κ) :
    LowIndependent G.val.val.graph κ.ord.cof := by
  obtain ⟨c,hc⟩ := G.property.2.2.2
  obtain ⟨b,hb⟩ := large_side hκ.aleph0_le c G.property.1
  intro x y hxy hx hy
  by_cases hxb : c x = b
  · have h : Cardinal.mk {z : G.val.val.verts // c z = c x} = κ := hxb.symm ▸ hb
    exact hx.not_ge (side_threshold hκ G.val.property G.property.2.2.1.le c hc x h)
  · have hyb : c y = b := by
      have hxy' := hc x y hxy
      cases hX : c x <;> cases hY : c y <;> cases b <;> simp_all
    have h : Cardinal.mk {z : G.val.val.verts // c z = c y} = κ := hyb.symm ▸ hb
    exact hy.not_ge (side_threshold hκ G.val.property G.property.2.2.1.le c hc y h)

abbrev StrictSmall (V : Type u) (δ : Cardinal.{u}) := {s : Set V // Cardinal.mk s < δ}

theorem mk_strict_small_le {δ : Cardinal.{u}} (hReg : δ.IsRegular) (hPow : δ ^< δ = δ)
    (hV : Cardinal.mk V ≤ δ) : Cardinal.mk (StrictSmall V δ) ≤ δ := by
  classical
  let C := δ.ord.ToType
  have hC : Cardinal.mk C = δ := Cardinal.mk_ord_toType δ
  have hω : ℵ₀ ≤ δ := hReg.aleph0_le
  let f : V ↪ C := Classical.choice ((Cardinal.le_def _ _).mp (hV.trans_eq hC.symm))
  let move : StrictSmall V δ → StrictSmall C δ :=
    fun A => ⟨f '' A.val,Cardinal.mk_image_le.trans_lt A.property⟩
  have hm : Function.Injective move := by
    intro a b h
    apply Subtype.ext
    apply Set.ext
    intro x
    have he := congrArg (fun t : StrictSmall C δ => t.val) h
    have hm (S : Set V) : f x ∈ f '' S ↔ x ∈ S :=
      ⟨fun ⟨y,hy,he⟩ => f.injective he ▸ hy,fun h => ⟨x,h,rfl⟩⟩
    exact (hm a.val).symm.trans ((Set.ext_iff.mp he (f x)).trans (hm b.val))
  refine (Cardinal.mk_le_of_injective hm).trans ?_
  let Q (i : C) : Set (Set C) := 𝒫 (Set.Iio i)
  have hUnion : {s : Set C | Cardinal.mk s < δ} ⊆ ⋃ i, Q i := by
    intro S hS
    have hNc : ¬ IsCofinal S := by
      intro hc
      have hle : δ ≤ Cardinal.mk S := ((Ordinal.cof_toType δ.ord).trans hReg.cof_ord) ▸ Order.cof_le hc
      exact hS.not_ge hle
    rw [IsCofinal] at hNc
    push Not at hNc
    obtain ⟨i,hi⟩ := hNc
    exact Set.mem_iUnion.mpr ⟨i,fun x hx => lt_of_not_ge (hi x hx)⟩
  have hQ (i : C) : Cardinal.mk (Q i) ≤ δ := by
    have hi : Cardinal.mk (Set.Iio i) < δ := by
      have hf : Cardinal.mk (Set.Iio i) < Cardinal.mk C :=
        Cardinal.mk_Iio_lt i (by rw [hC,Ordinal.type_toType])
      exact hf.trans_eq hC
    change Cardinal.mk (𝒫 (Set.Iio i)) ≤ δ
    rw [Cardinal.mk_powerset]
    have h₂ : (2 : Cardinal.{u}) ≤ δ := (Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hω
    exact (Cardinal.power_le_power_right h₂).trans ((Cardinal.le_powerlt δ hi).trans_eq hPow)
  refine (Cardinal.mk_subtype_le_of_subset hUnion).trans ((Cardinal.mk_iUnion_le Q).trans ?_)
  rw [hC]
  exact (mul_le_mul' le_rfl (ciSup_le' hQ)).trans_eq (Cardinal.mul_eq_self hω)

section ProxyPad

variable (δ : Cardinal.{u}) (G : SimpleGraph V)
abbrev ProxyPad := V ⊕ (V × δ.out)

def proxyAdj : ProxyPad (V := V) δ → ProxyPad (V := V) δ → Prop
  | .inl x,.inl y => G.Adj x y
  | .inl x,.inr (y,_) => x = y
  | .inr (x,_),.inl y => x = y
  | .inr (x,i),.inr (y,j) => x = y ∧ i ≠ j

def proxyPadGraph : SimpleGraph (ProxyPad (V := V) δ) where
  Adj := proxyAdj δ G
  symm := by
    constructor
    rintro (x|⟨x,i⟩) (y|⟨y,j⟩) h
    · exact G.adj_symm h
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm,h.2.symm⟩
  loopless := by
    constructor
    rintro (x|⟨x,i⟩) h
    · exact G.loopless.irrefl _ h
    · exact h.2 rfl

def proxyIn : G ↪g proxyPadGraph δ G :=
  { toFun := Sum.inl, inj' := fun _ _ h => Sum.inl.inj h, map_rel_iff' := Iff.rfl }

def proxyStar (x : V) : G.neighborSet x ⊕ δ.out ≃ (proxyPadGraph δ G).neighborSet (Sum.inl x) :=
  Equiv.ofBijective (fun y => match y with
    | .inl y => ⟨.inl y.val,y.property⟩
    | .inr y => ⟨.inr (x,y),rfl⟩)
    ⟨by
      rintro (a|a) (b|b) h
      all_goals
        have hh := congrArg (fun v : (proxyPadGraph δ G).neighborSet (Sum.inl x) => v.val) h
        simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Prod.mk.injEq,true_and] at hh
      · exact congrArg Sum.inl (Subtype.ext hh)
      · exact congrArg Sum.inr hh,
    by
      rintro ⟨(y|⟨j,y⟩),hy⟩
      · exact ⟨.inl ⟨y,hy⟩,rfl⟩
      · have h : x = j := hy
        subst j
        exact ⟨.inr y,rfl⟩⟩

theorem proxy_old_degree (x : V) :
    valency (proxyPadGraph δ G) (Sum.inl x) = valency G x + δ := by
  rw [valency,← Cardinal.mk_congr (proxyStar δ G x)]
  simp [valency]

def proxyLeafStar (x : V) (i : δ.out) :
    (ULift.{u} Unit ⊕ {j : δ.out // i ≠ j}) ≃
      (proxyPadGraph δ G).neighborSet (Sum.inr (x,i)) :=
  Equiv.ofBijective (fun y => match y with
    | .inl _ => ⟨.inl x,rfl⟩
    | .inr y => ⟨.inr (x,y.val),rfl,y.property⟩)
    ⟨by
      rintro (a|a) (b|b) h
      · have he : a = b := Subsingleton.elim _ _
        exact congrArg Sum.inl he
      · have hh := congrArg (fun v : (proxyPadGraph δ G).neighborSet (Sum.inr (x,i)) => v.val) h
        contradiction
      · have hh := congrArg (fun v : (proxyPadGraph δ G).neighborSet (Sum.inr (x,i)) => v.val) h
        contradiction
      · have hh := congrArg (fun v : (proxyPadGraph δ G).neighborSet (Sum.inr (x,i)) => v.val) h
        exact congrArg Sum.inr (Subtype.ext (congrArg Prod.snd (Sum.inr.inj hh))),
    by
      rintro ⟨(y|⟨j,y⟩),hy⟩
      · have h : x = y := hy
        subst y
        exact ⟨.inl (ULift.up ()),rfl⟩
      · have h : x = j := hy.1
        subst j
        exact ⟨.inr ⟨y,hy.2⟩,rfl⟩⟩

theorem proxy_leaf_degree (hδ : ℵ₀ ≤ δ) (x : V) (i : δ.out) :
    valency (proxyPadGraph δ G) (Sum.inr (x,i)) = δ := by
  have hI : Infinite δ.out := Cardinal.aleph0_le_mk_iff.mp ((Cardinal.mk_out δ).symm ▸ hδ)
  have he : {y : δ.out // i ≠ y} ≃ ({i}ᶜ : Set δ.out) :=
    Equiv.subtypeEquivRight (fun y => by simp [ne_comm])
  have hs : Cardinal.mk ({i} : Set δ.out) < Cardinal.mk δ.out := by
    rw [Cardinal.mk_singleton,Cardinal.mk_out]
    exact Cardinal.one_lt_aleph0.trans_le hδ
  rw [valency,← Cardinal.mk_congr (proxyLeafStar δ G x i),Cardinal.mk_sum,
    Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_congr he,Cardinal.mk_compl_of_infinite {i} hs,
    Cardinal.mk_out]
  have hu : Cardinal.mk (ULift.{u} Unit) = 1 := by simp
  rw [hu,add_comm,Cardinal.add_one_eq hδ]

theorem proxy_pad_bounds {κ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) (hδκ : δ < κ)
    (hV : Cardinal.mk V ≤ κ) (hG : ∀ x, valency G x < κ) :
    Cardinal.mk (ProxyPad (V := V) δ) ≤ κ ∧
      ∀ y, δ ≤ valency (proxyPadGraph δ G) y ∧ valency (proxyPadGraph δ G) y < κ := by
  have hκ := hδ.trans hδκ.le
  constructor
  · have hc : Cardinal.mk V * δ ≤ κ := (mul_le_mul' hV hδκ.le).trans_eq (Cardinal.mul_eq_self hκ)
    simp only [ProxyPad,Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_out]
    exact (add_le_add hV hc).trans_eq (Cardinal.add_eq_self hκ)
  · rintro (x|⟨x,i⟩)
    · rw [proxy_old_degree δ G x]
      exact ⟨le_add_of_nonneg_left zero_le,Cardinal.add_lt_of_lt hκ (hG x) hδκ⟩
    · rw [proxy_leaf_degree δ G hδ x i]
      exact ⟨le_rfl,hδκ⟩

end ProxyPad

section ProxyReadout

variable (δ : Cardinal.{u}) (H : SimpleGraph V)

abbrev OldHigh := {x : V // δ ≤ valency H x}
abbrev ProxySlot := {x : V // valency H x = δ}

structure ProxyTemplate (x : ProxySlot δ H) where
  packet : Set (OldHigh δ H)
  short : Cardinal.mk packet < δ
  incident : ∀ y ∈ packet, H.Adj x.val y.val

abbrev RestoreType := OldHigh δ H ⊕ (Σ x : ProxySlot δ H, ProxyTemplate δ H x)

theorem proxy_template_card (hReg : δ.IsRegular) (hPow : δ ^< δ = δ) (x : ProxySlot δ H) :
    Cardinal.mk (ProxyTemplate δ H x) ≤ δ := by
  let f (s : ProxyTemplate δ H x) : StrictSmall (H.neighborSet x.val) δ :=
    ⟨{y | ∃ w ∈ s.packet, w.val = y.val},by
      let g (w : s.packet) : H.neighborSet x.val := ⟨w.val.val,s.incident w.val w.property⟩
      have h : {y : H.neighborSet x.val | ∃ w ∈ s.packet, w.val = y.val} = Set.range g := by
        ext y
        constructor
        · intro hy
          obtain ⟨w,hw,he⟩ := hy
          exact ⟨⟨w,hw⟩,Subtype.ext he⟩
        · rintro ⟨⟨w,hw⟩,rfl⟩
          exact ⟨w,hw,rfl⟩
      rw [h]
      exact Cardinal.mk_range_le.trans_lt s.short⟩
  have hf : Function.Injective f := by
    intro S T he
    have h := congrArg (fun a : StrictSmall (H.neighborSet x.val) δ => a.val) he
    suffices hp : S.packet = T.packet by cases S; cases T; cases hp; rfl
    ext y
    constructor
    · intro hy
      let z : H.neighborSet x.val := ⟨y.val,S.incident y hy⟩
      have hz : z ∈ (f S).val := ⟨y,hy,rfl⟩
      rw [h] at hz
      obtain ⟨w,hw,hwz⟩ := hz
      exact Subtype.ext hwz ▸ hw
    · intro hy
      let z : H.neighborSet x.val := ⟨y.val,T.incident y hy⟩
      have hz : z ∈ (f T).val := ⟨y,hy,rfl⟩
      rw [← h] at hz
      obtain ⟨w,hw,hwz⟩ := hz
      exact Subtype.ext hwz ▸ hw
  exact (Cardinal.mk_le_of_injective hf).trans (mk_strict_small_le hReg hPow x.property.le)

def restoredAdj : RestoreType δ H → RestoreType δ H → Prop
  | .inl x,.inl y => H.Adj x.val y.val
  | .inl x,.inr t | .inr t,.inl x => x ∈ t.2.packet
  | .inr _,.inr _ => False

def restoredGraph : SimpleGraph (RestoreType δ H) where
  Adj := restoredAdj δ H
  symm := by
    constructor
    rintro (x|x) (y|y) h <;> first | exact H.adj_symm h | exact h
  loopless := by
    constructor
    rintro (x|x) h
    · exact H.loopless.irrefl _ h
    · exact h

def restoredNewStar (s : Σ x : ProxySlot δ H, ProxyTemplate δ H x) :
    s.2.packet ≃ (restoredGraph δ H).neighborSet (Sum.inr s) :=
  Equiv.ofBijective (fun y => ⟨.inl y.val,y.property⟩)
    ⟨fun _ _ he => Subtype.ext (Sum.inl.inj (congrArg Subtype.val he)),by
      rintro ⟨(y|y),hy⟩
      · exact ⟨⟨y,hy⟩,rfl⟩
      · exact hy.elim⟩

theorem restoredNewDeg (s : Σ x : ProxySlot δ H, ProxyTemplate δ H x) :
    valency (restoredGraph δ H) (Sum.inr s) = Cardinal.mk s.2.packet :=
  (Cardinal.mk_congr (restoredNewStar δ H s)).symm

abbrev AdjacentProxy (x : OldHigh δ H) := {t : ProxySlot δ H // H.Adj x.val t.val}

def restoredOldSlots (x : OldHigh δ H) :
    (restoredGraph δ H).neighborSet (Sum.inl x) ↪
      H.neighborSet x.val ⊕ (Σ t : AdjacentProxy δ H x, ProxyTemplate δ H t.val) := by
  let F (y : (restoredGraph δ H).neighborSet (Sum.inl x)) :
      H.neighborSet x.val ⊕ (Σ t : AdjacentProxy δ H x, ProxyTemplate δ H t.val) :=
    match y with
    | ⟨.inl y,h⟩ => .inl ⟨y.val,h⟩
    | ⟨.inr ⟨t,C⟩,h⟩ => .inr ⟨⟨t,H.adj_symm (C.incident x h)⟩,C⟩
  refine ⟨F,?_⟩
  rintro ⟨(a|⟨a,S⟩),ha⟩ ⟨(b|⟨b,T⟩),hb⟩ h
  · have hh := Sum.inl.inj h
    exact Subtype.ext (congrArg Sum.inl (Subtype.ext (congrArg (fun t : H.neighborSet x.val => t.val) hh)))
  · simp [F] at h
  · simp [F] at h
  · have hh := Sum.inr.inj h
    have pr := congrArg (fun z : Σ t : AdjacentProxy δ H x, ProxyTemplate δ H t.val => ⟨z.1.val,z.2⟩ :
      (Σ t : AdjacentProxy δ H x, ProxyTemplate δ H t.val) → Σ t : ProxySlot δ H, ProxyTemplate δ H t) hh
    exact Subtype.ext (congrArg Sum.inr pr)

theorem restoredOldDeg_le (hReg : δ.IsRegular) (hPow : δ ^< δ = δ) (x : OldHigh δ H) :
    valency (restoredGraph δ H) (.inl x) ≤ valency H x.val := by
  have hJ : Cardinal.mk (AdjacentProxy δ H x) ≤ valency H x.val := Cardinal.mk_le_of_injective
    (f := fun a : AdjacentProxy δ H x => (⟨a.val.val,a.property⟩ : H.neighborSet x.val))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : H.neighborSet x.val => z.val) h)))
  have hI := hReg.aleph0_le.trans x.property
  refine (Cardinal.mk_le_of_injective (restoredOldSlots δ H x).injective).trans ?_
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_sigma]
  have h1 := Cardinal.sum_le_sum _ (fun _ => δ) (fun (a : AdjacentProxy δ H x) =>
    proxy_template_card δ H hReg hPow a.val)
  rw [Cardinal.sum_const'] at h1
  have h2 : Cardinal.mk (AdjacentProxy δ H x) * δ ≤ valency H x.val :=
    (mul_le_mul' hJ x.property).trans_eq (Cardinal.mul_eq_self hI)
  exact (add_le_add le_rfl (h1.trans h2)).trans_eq (Cardinal.add_eq_self hI)

theorem restore_card {κ : Cardinal.{u}} (hReg : δ.IsRegular) (hPow : δ ^< δ = δ) (hδκ : δ ≤ κ)
    (hV : Cardinal.mk V ≤ κ) : Cardinal.mk (RestoreType δ H) ≤ κ := by
  have hκ := hReg.aleph0_le.trans hδκ
  have hJ : Cardinal.mk (ProxySlot δ H) ≤ κ := (Cardinal.mk_subtype_le _).trans hV
  have hN : Cardinal.mk (OldHigh δ H) ≤ κ := (Cardinal.mk_subtype_le _).trans hV
  have hS : Cardinal.mk (Σ x : ProxySlot δ H, ProxyTemplate δ H x) ≤ κ := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => δ) (fun x => proxy_template_card δ H hReg hPow x)).trans ?_
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hJ hδκ).trans_eq (Cardinal.mul_eq_self hκ)
  simp only [RestoreType,Cardinal.mk_sum,Cardinal.lift_id]
  exact (add_le_add hN hS).trans_eq (Cardinal.add_eq_self hκ)

def restoredHost {κ δ : Cardinal.{u}} (hReg : δ.IsRegular) (hPow : δ ^< δ = δ)
    (hδκ : δ < κ) (Y : CappedGraph κ) : CappedGraph κ := by
  let H := Y.val.graph
  let h := restore_card δ H hReg hPow hδκ.le Y.val.cardVertsLe
  let e := GraphCode.normalIso (restoredGraph δ H) h
  refine ⟨GraphCode.ofGraph (restoredGraph δ H) h,fun x => ?_⟩
  rw [valency_iso e.symm]
  rcases e.symm x with (z|z)
  · exact (restoredOldDeg_le δ H hReg hPow z).trans_lt (Y.property z.val)
  · exact (restoredNewDeg δ H z).trans_lt (z.2.short.trans hδκ)

end ProxyReadout

section ProxyTransport
variable {W : Type u} {H : SimpleGraph W} (G : SimpleGraph V) {δ : Cardinal.{u}}
variable (hδ : ℵ₀ ≤ δ) (hInd : LowIndependent G δ)
variable (f : proxyPadGraph δ G ↪g H) (hf : PreservesValency (proxyPadGraph δ G) H f)

def highImage (x : V) (_hx : δ ≤ valency G x) : OldHigh δ H :=
  ⟨f (Sum.inl x),(le_add_of_nonneg_left zero_le).trans_eq
    ((proxy_old_degree δ G x).symm.trans (hf (Sum.inl x)))⟩

def lowImageProxy (x : V) (hx : valency G x < δ) : ProxySlot δ H :=
  ⟨f (Sum.inl x),(hf _).symm.trans ((proxy_old_degree δ G x).trans
    ((Cardinal.add_eq_max' hδ).trans (max_eq_right hx.le)))⟩

def lowNeighbors (x : V) (hx : valency G x < δ) : G.neighborSet x ↪ OldHigh δ H :=
  ⟨fun y => highImage G f hf y.val
    (le_of_not_gt (fun hy => hInd x y.val y.property hx hy)),
    fun _ _ he => Subtype.ext (Sum.inl.inj (f.injective (congrArg Subtype.val he)))⟩

def lowImage (x : V) (hx : valency G x < δ) : Σ s : ProxySlot δ H, ProxyTemplate δ H s :=
  ⟨lowImageProxy G hδ f hf x hx,
    Set.range (lowNeighbors G hInd f hf x hx),Cardinal.mk_range_le.trans_lt hx,by
      rintro _ ⟨y,rfl⟩
      exact f.toHom.map_adj (show (proxyPadGraph δ G).Adj (.inl x) (.inl y.val) from y.property)⟩

theorem lowImage_exact (x : V) (hx : valency G x < δ) :
    Cardinal.mk (lowImage G hδ hInd f hf x hx).2.packet = valency G x := by
  simpa only [lowImage,valency,Cardinal.lift_id] using
    Cardinal.mk_range_eq_of_injective (lowNeighbors G hInd f hf x hx).injective

def proxyImage (x : V) : RestoreType δ H := by
  classical
  exact if hx : valency G x < δ then .inr (lowImage G hδ hInd f hf x hx)
    else .inl (highImage G f hf x (le_of_not_gt hx))

def proxyRead : G ↪g restoredGraph δ H where
  toFun := proxyImage G hδ hInd f hf
  inj' := by
    classical
    intro x y h
    by_cases hx : valency G x < δ <;> by_cases hy : valency G y < δ
    · simp only [proxyImage,dite_eq_left hx,dite_eq_left hy,Sum.inr.injEq] at h
      exact Sum.inl.inj (f.injective (congrArg (fun s : Σ x : ProxySlot δ H, ProxyTemplate δ H x => s.1.val) h))
    · simp [proxyImage,hx,hy] at h
    · simp [proxyImage,hx,hy] at h
    · simp only [proxyImage,dite_eq_right hx,dite_eq_right hy,Sum.inl.injEq] at h
      exact Sum.inl.inj (f.injective (congrArg Subtype.val h))
  map_rel_iff' := by
    classical
    intro x y
    change (restoredGraph δ H).Adj (proxyImage G hδ hInd f hf x) (proxyImage G hδ hInd f hf y) ↔ G.Adj x y
    by_cases hx : valency G x < δ <;> by_cases hy : valency G y < δ
    · rw [proxyImage,dite_eq_left hx,proxyImage,dite_eq_left hy]
      exact ⟨False.elim,fun h => hInd _ _ h hx hy⟩
    · rw [proxyImage,dite_eq_left hx,proxyImage,dite_eq_right hy]
      change (∃ t : G.neighborSet x, lowNeighbors G hInd f hf x hx t = highImage G f hf y _) ↔ _
      constructor
      · rintro ⟨t,ht⟩
        have he : t.val = y := Sum.inl.inj (f.injective (congrArg Subtype.val ht))
        exact he ▸ t.property
      · intro h
        exact ⟨⟨y,h⟩,rfl⟩
    · rw [proxyImage,dite_eq_right hx,proxyImage,dite_eq_left hy]
      change (∃ t : G.neighborSet y, lowNeighbors G hInd f hf y hy t = highImage G f hf x _) ↔ _
      constructor
      · rintro ⟨t,ht⟩
        have he : t.val = x := Sum.inl.inj (f.injective (congrArg Subtype.val ht))
        exact G.adj_symm (he ▸ t.property)
      · intro h
        exact ⟨⟨x,G.adj_symm h⟩,rfl⟩
    · rw [proxyImage,dite_eq_right hx,proxyImage,dite_eq_right hy]
      exact f.map_adj_iff

theorem proxy_read_valency (hReg : δ.IsRegular) (hPow : δ ^< δ = δ) :
    PreservesValency G (restoredGraph δ H) (proxyRead G hδ hInd f hf) := by
  classical
  intro x
  let e := proxyRead G hδ hInd f hf
  apply le_antisymm
  · exact Cardinal.mk_le_of_injective
      (f := fun a : G.neighborSet x => (⟨e a.val,e.toHom.map_adj a.property⟩ :
        (restoredGraph δ H).neighborSet (e x)))
      (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
  · change valency (restoredGraph δ H) (proxyImage G hδ hInd f hf x) ≤ valency G x
    by_cases hx : valency G x < δ
    · rw [proxyImage,dite_eq_left hx,restoredNewDeg δ H,lowImage_exact G hδ hInd f hf x hx]
    · rw [proxyImage,dite_eq_right hx]
      refine (restoredOldDeg_le δ H hReg hPow _).trans_eq ?_
      change valency H (f (Sum.inl x)) = valency G x
      rw [← hf _,proxy_old_degree δ G,Cardinal.add_eq_max (hδ.trans (le_of_not_gt hx)),
        max_eq_left (le_of_not_gt hx)]

end ProxyTransport

theorem bip_pack {κ : Cardinal.{u}} (hκ : κ.IsSingular) (hPow : κ.ord.cof ^< κ.ord.cof = κ.ord.cof)
    (X : BipGuest κ) :
    ∃ T : HighGuest κ κ.ord.cof, ∀ H : CappedGraph κ, UnrootedValMode false T.val.val H.val →
      UnrootedValMode false X.val.val
        (restoredHost (Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hκ.aleph0_le)) hPow hκ.cof_ord_lt H).val := by
  let δ := κ.ord.cof
  have hδ := cof_infinite hκ
  have hReg := Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hκ.aleph0_le)
  have hInd := bip_low_independent hκ X
  let G := X.val.val.graph
  let K := proxyPadGraph δ G
  obtain ⟨hKsize,hKcaps⟩ := proxy_pad_bounds δ G hδ hκ.cof_ord_lt X.val.val.cardVertsLe X.val.property
  let T := GraphCode.ofGraph K hKsize
  let e : K ≃g T.graph := GraphCode.normalIso K hKsize
  have htLo (x : T.verts) : δ ≤ valency T.graph x := by
    rw [valency_iso e.symm]; exact (hKcaps _).1
  have htHi (x : T.verts) : valency T.graph x < κ := by
    rw [valency_iso e.symm]; exact (hKcaps _).2
  refine ⟨⟨⟨T,htHi⟩,htLo⟩,?_⟩
  rintro H ⟨f,hf,_⟩
  let g : K ↪g H.val.graph := f.comp e.toEmbedding
  have hg : PreservesValency K H.val.graph g := fun x => (valency_iso e x).trans (hf (e x))
  let r := proxyRead G hδ hInd g hg
  let hcard := restore_card δ H.val.graph hReg hPow hκ.cof_ord_lt.le H.val.cardVertsLe
  let n := GraphCode.normalIso (restoredGraph δ H.val.graph) hcard
  refine ⟨n.toEmbedding.comp r,fun x => ?_,fun hn => Bool.noConfusion hn⟩
  exact (proxy_read_valency G hδ hInd g hg hReg hPow x).trans (valency_iso n (r x))

theorem high_governs_bip {κ q : Cardinal.{u}} (hκ : κ.IsSingular)
    (hPow : κ.ord.cof ^< κ.ord.cof = κ.ord.cof)
    (h : HighInternalCover κ κ.ord.cof q) : BipCover κ q :=
  cofinalAt_of_coding (fun X : BipGuest κ => (bip_pack hκ hPow X).choose)
    (fun H : CappedGraph κ =>
      (restoredHost (Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord hκ.aleph0_le)) hPow hκ.cof_ord_lt H).val)
    (fun X H he => (bip_pack hκ hPow X).choose_spec H he) q h

theorem bip_iff_high {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hPow : κ.ord.cof ^< κ.ord.cof = κ.ord.cof) (q : Cardinal.{u}) :
    BipCover κ q ↔ HighInternalCover κ κ.ord.cof q :=
  ⟨fun h => balanced_governs_high hκ (bip_cover_restrict_balanced h),high_governs_bip hκ hPow⟩

open IU.ValencyUpper
open BlockIncidence.InternalSparse.PairedAligned
open BlockIncidence.InternalSparse.SparseContextLower
open BlockIncidence.InternalSparse.ConnectedRealLower

section RootLower
variable {I : Type u} [Nonempty I] {κ θ : Cardinal.{u}} {b : I → Cardinal.{u}}
variable (S : Scales I κ b) (hθ : ℵ₀ ≤ θ) (hθb : ∀ i, θ ≤ b i)

def highFork (X : Tuple b) : HighGuest κ θ := by
  let G := (pack S X).base.graph
  have hh := proxy_pad_bounds θ G hθ ((hθb Classical.ofNonempty).trans_lt (S.below _))
    (pack S X).base.cardVertsLe (packDegree S X)
  let e := GraphCode.normalIso (proxyPadGraph θ G) hh.1
  exact ⟨⟨GraphCode.ofGraph _ hh.1,fun v => (valency_iso e.symm v).trans_lt (hh.2 _).2⟩,
    fun v => by rw [valency_iso e.symm]; exact (hh.2 (e.symm v)).1⟩

theorem highFork_read (X : Tuple b) {Y : CappedGraph κ}
    (h : UnrootedValMode false (highFork S hθ hθb X).val.val Y.val) :
    ∃ v : Y.val.verts, X ≤ read S ⟨Y.val,v⟩ := by
  classical
  let P := pack S X
  let G := P.base.graph
  have hh := proxy_pad_bounds θ G hθ ((hθb Classical.ofNonempty).trans_lt (S.below _))
    P.base.cardVertsLe (packDegree S X)
  let e := GraphCode.normalIso (proxyPadGraph θ G) hh.1
  obtain ⟨f,hf,_⟩ := h
  let g : proxyPadGraph θ G ↪g Y.val.graph := f.comp e.toEmbedding
  have hg : PreservesValency (proxyPadGraph θ G) Y.val.graph g := fun x =>
    (valency_iso e x).trans (hf (e x))
  let o : RootFork (fun i => (X i).verts) (IU.Root.Pad b) := none
  let j := packIso S X
  let F := g.comp ((proxyIn θ G).comp j.toEmbedding)
  let v := F o
  refine ⟨v,?_⟩
  intro i
  have hV : valency Y.val.graph v ≤ b i := by
    change valency Y.val.graph (g (Sum.inl (j o))) ≤ b i
    rw [← hg _,proxy_old_degree θ G,← valency_iso j,fork_root_valency]
    exact (add_le_add (S.indexSmall i) (hθb i)).trans_eq (Cardinal.add_eq_self (S.infinite i))
  let a := hub (fun i => (X i).verts) (IU.Root.Pad b) i
  have ha : valency Y.val.graph (F a) = b i := by
    change valency Y.val.graph (g (Sum.inl (j a))) = b i
    rw [← hg _,proxy_old_degree θ G,← valency_iso j]
    have hP : ℵ₀ ≤ Cardinal.mk (IU.Root.Pad b i) := (S.infinite i).trans_eq (Cardinal.mk_out _).symm
    have hX : Cardinal.mk (X i).verts ≤ Cardinal.mk (IU.Root.Pad b i) :=
      (X i).cardVertsLe.trans_eq (Cardinal.mk_out _).symm
    have he := (fork_vertex_valency (fun i => (X i).graph) (IU.Root.Pad b) i none hP hX).trans
      (Cardinal.mk_out _)
    rw [show valency (forkGraph (fun i => (X i).graph) (IU.Root.Pad b)) a = b i from he,
      Cardinal.add_eq_max (S.infinite i),max_eq_left (hθb i)]
  let J := intoForkOriginal (fun i => (X i).graph) (IU.Root.Pad b) i
  let into := F.comp J
  have hRoot : Y.val.graph.Adj v (F a) := F.toHom.map_adj (fork_adj_root_hub (fun i => (X i).graph) (IU.Root.Pad b) i)
  have hNo (x : (X i).verts) : into x ≠ v := fun he => fork_original_not_root
    (fun i => (X i).graph) (IU.Root.Pad b) i x (F.injective he)
  have hAdj (x : (X i).verts) : Y.val.graph.Adj (F a) (into x) :=
    F.toHom.map_adj (fork_adj_hub_original (fun i => (X i).graph) (IU.Root.Pad b) i x)
  have hDec := intoRootDecode (X i).graph Y.val.graph into v (F a) (b i) hRoot ha hNo hAdj
  change Nonempty ((X i).graph ↪g (read S ⟨Y.val,v⟩ i).graph)
  unfold read
  rw [dite_eq_left hV]
  exact ⟨(GraphCode.normalIso _ _).toEmbedding.comp hDec⟩

include S hθ hθb in
theorem high_root_product {q : Cardinal.{u}} (h : HighInternalCover κ θ q) :
    Order.cof (Tuple b) ≤ q * κ := by
  obtain ⟨E,hE,hCover⟩ := h
  let decode (w : Σ Y : E,Y.val.val.verts) : Tuple b := read S ⟨w.1.val.val,w.2⟩
  apply (orderCof_le_iff_cofinalAt _).mpr
  have hCard : Cardinal.mk (Σ Y : E,Y.val.val.verts) ≤ q * κ := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_sum _ (fun _ => κ) (fun Y => Y.val.val.cardVertsLe)).trans
      (by rw [Cardinal.sum_const']; exact mul_le_mul' hE le_rfl)
  refine ⟨Set.range decode,Cardinal.mk_range_le.trans hCard,fun X => ?_⟩
  obtain ⟨Y,hY,hy⟩ := hCover (highFork S hθ hθb X)
  obtain ⟨v,hv⟩ := highFork_read S hθ hθb X hy
  exact ⟨decode ⟨⟨Y,hY⟩,v⟩,⟨⟨⟨Y,hY⟩,v⟩,rfl⟩,hv⟩

end RootLower

theorem high_omega_C_lower {τ q : Cardinal.{u}} (hτ : ℵ₀ ≤ τ)
    (hτκ : τ < (alephOmega : Cardinal.{u})) (h : HighInternalCover alephOmega τ q) :
    (sparseTailNumber : Cardinal.{u}) ≤ q := by
  have hκ := Cardinal.isSingular_aleph_omega0.aleph0_le
  obtain ⟨k,hk⟩ := thresholds_cofinal τ hτκ
  have hScale (i : ULift.{u} ℕ) : τ ≤ omegaScale k i :=
    hk.trans (Cardinal.aleph_le_aleph.mpr (by
      exact_mod_cast Nat.le_add_right (k+1) i.down))
  have hp := high_root_product (omegaScales k) hτ hScale h
  have hPC := (sparseTail_le.{u} k).trans hp
  have hqpos : 1 ≤ q := by
    obtain ⟨E,hE,hcov⟩ := h
    have G : HighGuest (alephOmega : Cardinal.{u}) τ :=
      ⟨⟨⟨∅,⊥⟩,fun x => x.property.elim⟩,fun x => x.property.elim⟩
    obtain ⟨Y,hY,_⟩ := hcov G
    exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨Y,hY⟩⟩)).trans hE
  rcases sparseTail_dichotomy.{u} with hOne|hLarge
  · exact hOne.symm ▸ hqpos
  · have hq : (alephOmega : Cardinal.{u}) ≤ q := by
      by_contra! h
      exact hLarge.not_ge (hPC.trans_eq ((Cardinal.mul_eq_max_of_aleph0_le_right (Cardinal.one_le_iff_ne_zero.mp hqpos) hκ).trans (max_eq_right h.le)))
    exact hPC.trans_eq ((Cardinal.mul_eq_max (hκ.trans hq) hκ).trans (max_eq_left hq))

section FinitelyLow

variable (G : SimpleGraph V) {τ : Cardinal.{u}}

abbrev LowVertices := {x : V // valency G x < τ}

theorem exceptional_le_low (hτ : ℵ₀ ≤ τ) :
    Cardinal.mk (UpperWrhoExceptional G) ≤ Cardinal.mk (LowVertices G (τ := τ)) := by
  let p (C : UpperWrhoExceptional G) : V := C.property.2.nonempty.choose
  have hp (C : UpperWrhoExceptional G) : p C ∈ C.val ∧ valency G (p C) < ℵ₀ :=
    C.property.2.nonempty.choose_spec
  let f (C : UpperWrhoExceptional G) : LowVertices G (τ := τ) :=
    ⟨p C,(hp C).2.trans_le hτ⟩
  apply Cardinal.mk_le_of_injective (f := f)
  intro C D he
  apply Subtype.ext
  obtain ⟨c,_,hc⟩ := C.property.1
  obtain ⟨d,_,hd⟩ := D.property.1
  have hcd : p C = p D := congrArg (fun a : LowVertices G (τ := τ) => a.val) he
  have hc' : (countableDegreeGraph G).Reachable c (p C) := by
    change p C ∈ {z | (countableDegreeGraph G).Reachable c z}
    rw [← hc]
    exact (hp C).1
  have hd' : (countableDegreeGraph G).Reachable d (p D) := by
    change p D ∈ {z | (countableDegreeGraph G).Reachable d z}
    rw [← hd]
    exact (hp D).1
  have hR : (countableDegreeGraph G).Reachable c d := hc'.trans (hcd.symm ▸ hd'.symm)
  rw [hc,hd]
  ext z
  exact ⟨hR.symm.trans,hR.trans⟩

theorem no_exceptional_of_finite_low (hτ : ℵ₀ ≤ τ) (hF : Cardinal.mk (LowVertices G (τ := τ)) < ℵ₀) :
    Cardinal.mk (UpperWrhoExceptional G) = 0 := by
  let : IsEmpty (UpperWrhoExceptional G) := ⟨fun C => by
    have he : Cardinal.mk {x : V // x ∈ C.val ∧ valency G x < ℵ₀} ≤
        Cardinal.mk (LowVertices G (τ := τ)) :=
      Cardinal.mk_subtype_le_of_subset (fun _ h => h.2.trans_le hτ)
    exact (he.trans_lt hF).not_ge (Cardinal.aleph0_le_mk_set.mpr C.property.2)⟩
  exact Cardinal.mk_eq_zero _

end FinitelyLow

abbrev FewLowGuest (κ τ ρ : Cardinal.{u}) := {G : CappedGraph κ //
  Cardinal.mk (LowVertices G.val.graph (τ := τ)) ≤ ρ}

def FewLowCover (κ τ ρ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : FewLowGuest κ τ ρ) (H : CappedGraph κ) => UnrootedValMode false G.val.val H.val) q

theorem few_low_implies_high {κ τ ρ q : Cardinal.{u}} (h : FewLowCover κ τ ρ q) :
    HighInternalCover κ τ q := by
  refine cofinalAt_of_coding (fun G : HighGuest κ τ => (⟨G.val,?_⟩ : FewLowGuest κ τ ρ))
    id (fun _ _ hm => hm) q h
  have : IsEmpty (LowVertices G.val.val.graph (τ := τ)) := ⟨fun x => (G.property x.val).not_gt x.property⟩
  exact (Cardinal.mk_eq_zero _).trans_le bot_le

theorem ray_count (s : ℕ → Bool) : Cardinal.mk (RayVertex.{u} s) ≤ ℵ₀ := by
  let f : RayVertex.{u} s → ULift.{u} (ℕ ⊕ (ℕ × ℕ)) :=
    fun v => ULift.up (match v with
      | .spine n => .inl n
      | .leaf n j => .inr (n,j.val))
  have h : Function.Injective f := by
    rintro (a|⟨a,i⟩) (b|⟨b,j⟩) he
    all_goals
      have hh := congrArg ULift.down he
      simp only [f,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Prod.mk.injEq] at hh
    · exact congrArg RayVertex.spine hh
    · obtain ⟨rfl,hh⟩ := hh
      exact congrArg (RayVertex.leaf a) (Fin.ext hh)
  exact (Cardinal.mk_le_of_injective h).trans Cardinal.mk_le_aleph0

abbrev RayFamily {ρ : Cardinal.{u}} (S : SmallSubset BinaryCode.{u} ρ) :=
  Σ s : S.val, RayVertex.{u} s.val.down

def rays {ρ : Cardinal.{u}} (S : SmallSubset BinaryCode.{u} ρ) : SimpleGraph (RayFamily S) :=
  sigmaGraph (fun s : S.val => DecoratedRay.{u} s.val.down)

theorem rays_size {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) (S : SmallSubset BinaryCode.{u} ρ) :
    Cardinal.mk (RayFamily S) ≤ ρ := by
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ : S.val => ρ) (fun s => (ray_count s.val.down).trans hρ)).trans ?_
  rw [Cardinal.sum_const']
  exact (mul_le_mul' S.property le_rfl).trans_eq (Cardinal.mul_eq_self hρ)

theorem rays_finite {ρ : Cardinal.{u}} (S : SmallSubset BinaryCode.{u} ρ) (x : RayFamily S) :
    valency (rays S) x < ℵ₀ := by
  obtain ⟨i,y⟩ := x
  let : Finite ((DecoratedRay i.val.down).neighborSet y) := ray_finite_neighborSet y
  exact (sigmaGraphIn_valency (fun s : S.val => DecoratedRay.{u} s.val.down) i y).symm.trans_lt
    (Cardinal.lt_aleph0_of_finite ((DecoratedRay i.val.down).neighborSet y))

def rayPacketGuest {κ τ ρ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hρ : ℵ₀ ≤ ρ) (hρκ : ρ ≤ κ)
    (S : SmallSubset BinaryCode.{u} ρ) : FewLowGuest κ τ ρ := by
  let hc := (rays_size hρ S).trans hρκ
  let e := GraphCode.normalIso (rays S) hc
  refine ⟨⟨GraphCode.ofGraph (rays S) hc,fun x => ?_⟩,?_⟩
  · rw [valency_iso e.symm]
    exact (rays_finite S _).trans hκ
  · exact (Cardinal.mk_subtype_le _).trans ((Cardinal.mk_congr e.toEquiv).symm.le.trans (rays_size hρ S))

theorem ray_packet_read {κ τ ρ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hρ : ℵ₀ ≤ ρ) (hρκ : ρ ≤ κ)
    (S : SmallSubset BinaryCode.{u} ρ) (Y : CappedGraph κ)
    (h : UnrootedValMode false (rayPacketGuest (τ := τ) hκ hρ hρκ S).val.val Y.val) :
    S.val ⊆ RealizedRayCodes Y.val.graph := by
  rintro c hc
  obtain ⟨f,hf,_⟩ := h
  let i : S.val := ⟨c,hc⟩
  let e := GraphCode.normalIso (rays S) ((rays_size hρ S).trans hρκ)
  let g := sigmaGraphIn (fun s : S.val => DecoratedRay.{u} s.val.down) i
  let p := f.comp (e.toEmbedding.comp g)
  have hp : PreservesValency (DecoratedRay c.down) Y.val.graph p :=
    fun x => (sigmaGraphIn_valency (fun s : S.val => DecoratedRay.{u} s.val.down) i x).trans
      ((valency_iso e (g x)).trans (hf (e (g x))))
  exact ⟨p.toHom,p.injective,hp⟩

theorem few_low_E_lower {κ τ ρ q : Cardinal.{u}} (hκ : ℵ₀ < κ) (hρ : ℵ₀ ≤ ρ) (hρκ : ρ ≤ κ)
    (h : FewLowCover κ τ ρ q) : wrhoRealCoverNumber BinaryCode.{u} ρ κ ≤ q := by
  apply csInf_le (OrderBot.bddBelow _)
  refine cofinalAt_of_coding (rayPacketGuest (τ := τ) hκ hρ hρκ)
    (fun Y : CappedGraph κ => (⟨RealizedRayCodes Y.val.graph,
      (mk_realizedRayCodes_le _).trans Y.val.cardVertsLe⟩ : SmallSubset BinaryCode κ)) ?_ q h
  exact ray_packet_read hκ hρ hρκ

def omegaLowBudget (ρ : Cardinal.{u}) : Cardinal.{u} :=
  if ρ < ℵ₀ then sparseTailNumber else max sparseTailNumber (wrhoRealCoverNumber BinaryCode.{u} ρ alephOmega)

theorem omega_few_low_exact {τ ρ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ)
    (hτκ : τ < (alephOmega : Cardinal.{u})) (hρκ : ρ ≤ alephOmega) (q : Cardinal.{u}) :
    FewLowCover alephOmega τ ρ q ↔ omegaLowBudget ρ ≤ q := by
  classical
  have hSing : (alephOmega : Cardinal.{u}).IsSingular := Cardinal.isSingular_aleph_omega0
  have hκ : ℵ₀ < (alephOmega : Cardinal.{u}) := hSing.aleph0_le.lt_of_ne
    (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ hSing))
  have hbase (r : Cardinal.{u}) (hr : r ≤ (alephOmega : Cardinal.{u}))
      (he : ∀ X : FewLowGuest (alephOmega : Cardinal.{u}) τ ρ,
        Cardinal.mk (UpperWrhoExceptional X.val.val.graph) ≤ r) :
      FewLowCover alephOmega τ ρ (max sparseTailNumber (wrhoRealCoverNumber BinaryCode.{u} r alephOmega)) := by
    have h := wrho_aleph_omega_internal_cover r BinaryCode.{u} binaryCode_card hr
    rw [tailInf_eq] at h
    exact cofinalAt_of_coding (fun X : FewLowGuest alephOmega τ ρ =>
        (⟨X.val.val,X.val.property,he X⟩ : WrhoGuestCode alephOmega r))
      (fun Y : WrhoCappedCode alephOmega => (⟨Y.val,Y.property⟩ : CappedGraph alephOmega))
      (fun _ _ ⟨f,hf⟩ => ⟨f,hf,fun z => Bool.noConfusion z⟩) _ h
  have hC (h : FewLowCover alephOmega τ ρ q) : (sparseTailNumber : Cardinal.{u}) ≤ q :=
    high_omega_C_lower hτ hτκ (few_low_implies_high h)
  have enlarge {c : Cardinal.{u}} (hc : c ≤ q) (h : FewLowCover alephOmega τ ρ c) :
      FewLowCover alephOmega τ ρ q := by
    obtain ⟨P,hP,hh⟩ := h
    exact ⟨P,hP.trans hc,hh⟩
  by_cases hF : ρ < ℵ₀
  · rw [omegaLowBudget,ite_eq_left hF]
    refine ⟨hC,fun hq => enlarge hq ?_⟩
    have h := hbase 0 bot_le (fun X => (no_exceptional_of_finite_low _ hτ
      (X.property.trans_lt hF)).le)
    have hZero : wrhoRealCoverNumber BinaryCode.{u} 0 alephOmega ≤ 1 := by
      apply csInf_le (OrderBot.bddBelow _)
      let s : SmallSubset BinaryCode.{u} (alephOmega : Cardinal.{u}) := ⟨∅,by simp⟩
      refine ⟨{s},(Cardinal.mk_singleton s).le,fun x => ⟨s,Set.mem_singleton _,?_⟩⟩
      have hx : x.val = ∅ := Cardinal.mk_set_eq_zero_iff.mp (x.property.antisymm (zero_le))
      simp [s,hx]
    have hOne : (1 : Cardinal.{u}) ≤ sparseTailNumber := by
      rcases sparseTail_dichotomy.{u} with h₁|h₁
      · exact h₁.ge
      · exact (Cardinal.one_lt_aleph0.trans_le hSing.aleph0_le).le.trans h₁.le
    rwa [max_eq_left (hZero.trans hOne)] at h
  · have hi := le_of_not_gt hF
    rw [omegaLowBudget,ite_eq_right hF]
    exact ⟨fun h => max_le (hC h) (few_low_E_lower hκ hi hρκ h),fun hq =>
      enlarge hq (hbase ρ hρκ (fun X => (exceptional_le_low X.val.val.graph hτ).trans X.property))⟩

theorem high_iff_zero_low {κ τ q : Cardinal.{u}} :
    HighInternalCover κ τ q ↔ FewLowCover κ τ 0 q := by
  refine ⟨?_,few_low_implies_high⟩
  intro h
  refine cofinalAt_of_coding (fun X : FewLowGuest κ τ 0 => (⟨X.val,?_⟩ : HighGuest κ τ))
    id (fun _ _ hl => hl) q h
  intro x
  apply le_of_not_gt
  intro hx
  have he : Cardinal.mk (LowVertices X.val.val.graph (τ := τ)) = 0 :=
    X.property.antisymm zero_le
  exact (Cardinal.mk_ne_zero_iff.mpr ⟨⟨x,hx⟩⟩) he

theorem omega_cof : (alephOmega : Cardinal.{u}).ord.cof = ℵ₀ := by
  change (ℵ_ (Ordinal.omega0 : Ordinal.{u})).ord.cof = ℵ₀
  rw [Cardinal.ord_aleph,Ordinal.cof_omega Ordinal.isSuccLimit_omega0,Ordinal.cof_omega0]

theorem bip_omega_C (q : Cardinal.{u}) :
    BipCover (alephOmega : Cardinal.{u}) q ↔ sparseTailNumber ≤ q := by
  have hs : (alephOmega : Cardinal.{u}).IsSingular := Cardinal.isSingular_aleph_omega0
  have hω : ℵ₀ < (alephOmega : Cardinal.{u}) := hs.aleph0_le.lt_of_ne
    (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ hs))
  have hp : (alephOmega : Cardinal.{u}).ord.cof ^< (alephOmega : Cardinal.{u}).ord.cof = (alephOmega : Cardinal.{u}).ord.cof := by
    rw [omega_cof]
    exact Cardinal.powerlt_aleph0 le_rfl
  rw [bip_iff_high hs hp,omega_cof,high_iff_zero_low,omega_few_low_exact le_rfl hω zero_le,
    omegaLowBudget,ite_eq_left Cardinal.aleph0_pos]

theorem tail_one_le {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    1 ≤ ordinaryWrhoTailMinimum κ := by
  let : Nonempty (Set.Iio κ) := ⟨⟨0,hκ.pos⟩⟩
  apply le_ciInf
  intro k
  let : Nonempty (OrdinaryWrhoTuple κ k.val) := ⟨fun _ => ⟨∅,⊥⟩⟩
  exact Cardinal.one_le_iff_ne_zero.mpr Order.cof_ne_zero

theorem successor_C_dichotomy {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    ordinaryWrhoTailMinimum κ = 1 ∨ κ < ordinaryWrhoTailMinimum κ := by
  classical
  by_cases h : ∃ k : Set.Iio κ, ∀ i : SuccessorEntry κ k.val, ordinaryHostNumber (entryScale i) = 1
  · obtain ⟨k,hk⟩ := h
    let U (i : SuccessorEntry κ k.val) :=
      ((Order.cof_eq_one_iff (α := GraphCode (entryScale i))).mp (hk i)).choose
    have ht : Order.cof (OrdinaryWrhoTuple κ k.val) = 1 :=
      Order.cof_eq_one_iff.mpr ⟨U,fun X i =>
        ((Order.cof_eq_one_iff (α := GraphCode (entryScale i))).mp (hk i)).choose_spec (X i)⟩
    exact Or.inl (le_antisymm ((ciInf_le' (fun j : Set.Iio κ => Order.cof
      (OrdinaryWrhoTuple κ j.val)) k).trans_eq ht) (tail_one_le hκ))
  · right
    obtain ⟨k₀,hk₀⟩ := ordinaryWrhoTailMinimum_attained κ hκ.pos
    have hω : ℵ₀ < κ := hκ.aleph0_le.lt_of_ne
      (fun he => Cardinal.not_isSingular_aleph0 (he.symm ▸ hκ))
    let k : Set.Iio κ := ⟨max k₀.val ℵ₀,max_lt k₀.property hω⟩
    have hCover := (orderCof_le_iff_cofinalAt _).mp hk₀.le
    have hCut := ordinaryWrhoTail_cover_restrict (le_max_left k₀.val ℵ₀) hCover
    have hUpper := (orderCof_le_iff_cofinalAt _).mpr hCut
    have hk : Order.cof (OrdinaryWrhoTuple κ k.val) = ordinaryWrhoTailMinimum κ :=
      le_antisymm hUpper (ciInf_le' (fun j : Set.Iio κ => Order.cof (OrdinaryWrhoTuple κ j.val)) k)
    rw [← hk]
    apply diagonal_product (entryScale (κ := κ) (k := k.val))
      (fun i => (le_max_right k₀.val ℵ₀).trans i.property.1)
    intro d hd
    let t : Set.Iio κ := ⟨max k.val (Order.succ d),max_lt k.property (hκ.isSuccLimit.succ_lt hd)⟩
    have hbad : ¬ ∀ i : SuccessorEntry κ t.val, ordinaryHostNumber (entryScale i) = 1 := fun ht => h ⟨t,ht⟩
    push Not at hbad
    obtain ⟨j,hj⟩ := hbad
    let i : SuccessorEntry κ k.val := ⟨j.val,(le_max_left _ _).trans j.property.1,j.property.2⟩
    refine ⟨i,(Order.lt_succ d).trans_le ((le_max_right _ _).trans j.property.1),?_⟩
    exact (one_le_ordinaryHostNumber _).lt_of_ne hj.symm

theorem high_finite_ladder_C_lower {κ θ q : Cardinal.{u}} (hκ : κ.IsSingular) (hθ : ℵ₀ ≤ θ)
    (hθκ : θ < κ) (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (h : HighInternalCover κ θ q) : ordinaryWrhoTailMinimum κ ≤ q := by
  let k : Set.Iio κ := ⟨Order.succ θ,hκ.isSuccLimit.succ_lt hθκ⟩
  let I := SuccessorEntry κ k.val
  let b := entryScale (κ := κ) (k := k.val)
  have hkb : ∀ i : I, θ ≤ b i := fun i => (Order.le_succ θ).trans i.property.1
  have hS : Scales I κ b := ⟨hκ.aleph0_le,fun i => hθ.trans (hkb i),fun i => i.val.value_lt,
    fun i => (mk_ladder_entry_le_aleph0 hSup (Order.le_succ θ)).trans (hθ.trans (hkb i)),
    successor_tail_iSup hκ k.property⟩
  have : Nonempty I := by
    obtain ⟨i,_⟩ := exists_lt_of_lt_ciSup' (hS.cofinal ▸ hκ.pos)
    exact ⟨i⟩
  have hc := (ciInf_le' (fun t : Set.Iio κ => Order.cof (OrdinaryWrhoTuple κ t.val)) k).trans
    (high_root_product hS hθ hkb h)
  have hqpos : 1 ≤ q := by
    obtain ⟨E,hE,hcov⟩ := h
    have G : HighGuest κ θ := ⟨⟨⟨∅,⊥⟩,fun x => x.property.elim⟩,fun x => x.property.elim⟩
    obtain ⟨Y,hY,_⟩ := hcov G
    exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨Y,hY⟩⟩)).trans hE
  rcases successor_C_dichotomy hκ with hOne|hLarge
  · exact hOne.symm ▸ hqpos
  · have hq : κ ≤ q := by
      by_contra! h'
      exact hLarge.not_ge (hc.trans_eq ((Cardinal.mul_eq_max_of_aleph0_le_right
        (Cardinal.one_le_iff_ne_zero.mp hqpos) hκ.aleph0_le).trans (max_eq_right h'.le)))
    exact hc.trans_eq ((Cardinal.mul_eq_max (hκ.aleph0_le.trans hq) hκ.aleph0_le).trans (max_eq_left hq))

section CountedHigh

variable {N : Type u} {κ θ : Cardinal.{u}} (D : LabeledNameGraph N κ θ)

def BottomCofinal (B : FiniteBanks D) : Prop :=
  ∀ j : OccupiedEntries D, ∀ s : ExactBottomPool D j.val,
    ∃ t ∈ (B.menu j).val, s.val.val ⊆ t.val.val

def cofinalBottomMenu (b : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) (hθb : θ ≤ b) (hbκ : b < κ)
    (hN : Cardinal.mk {z : N | D.entry z ≤ b} ≤ b)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) :
    {A : BottomChoice D b // ∀ s : ExactBottomPool D b, ∃ t ∈ A.val, s.val.val ⊆ t.val.val} := by
  let U := bottomTokenPool D b
  have hU : Cardinal.mk U ≤ b := Cardinal.mk_image_le.trans hN
  have hr : θ ≤ (bottomRank D).value := (bottomRank_value D).ge
  let HC := lift_cofinal_bags U
    (finite_ladder_carrier_cover hθ hθb hbκ hSup (bottomRank D).value hr U hU)
  let F := HC.choose
  let g (s : F.bank) : ExactBottomPool D b := ⟨s.val,HC.choose_spec.1 s.val s.property⟩
  refine ⟨⟨Set.range g,Cardinal.mk_range_le.trans F.count⟩,fun s => ?_⟩
  obtain ⟨t,ht,hts⟩ := HC.choose_spec.2 s.val s.property
  exact ⟨g ⟨t,ht⟩,⟨⟨t,ht⟩,rfl⟩,hts⟩

def cofinalHighBanks (hθ : ℵ₀ ≤ θ)
    (hN : ∀ j : OccupiedEntries D, Cardinal.mk {z : N | D.entry z ≤ j.val} ≤ j.val)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) :
    {B : FiniteBanks D // BottomCofinal D B} := by
  have hx (j : OccupiedEntries D) : θ ≤ j.val ∧ j.val < κ := by
    obtain ⟨x,hx⟩ := j.property
    change D.entry x = j.val at hx
    rw [← hx]
    exact ⟨(D.theta_lt_entry x).le,D.entry_lt_cap x⟩
  let B (j : OccupiedEntries D) := cofinalBottomMenu D j.val hθ (hx j).1 (hx j).2 (hN j) hSup
  exact ⟨⟨fun j => (B j).val,fun j => buildFiniteEntryCatalogue D j.val (B j).val hθ
    (hx j).1 (hx j).2 (hN j) hSup⟩,fun j => (B j).property⟩

structure HighChosen (B : FiniteBanks D) (b : OccupiedEntries D) (r : DegreeCode κ)
    (asked : SmallSubset (D.Token r) r.value) where
  bag : SmallSubset (D.Token r) r.value
  contained : asked.val ⊆ bag.val
  inBank : bag ∈ ((B.atEntry b).atRank r).bank

def chooseHighBag (B : FiniteBanks D) (hB : BottomCofinal D B) (b : OccupiedEntries D)
    (r : DegreeCode κ) (hr : θ ≤ r.value) (asked : SmallSubset (D.Token r) r.value)
    (hLegal : asked.val ⊆ FiniteBucketLegal D B b r) : HighChosen D B b r asked := by
  classical
  by_cases h : r.value = θ
  · have he := eq_bottomRank D h
    subst r
    have hAsk : asked ∈ ExactBottomPool D b.val := by
      change asked.val ⊆ bottomTokenPool D b.val
      rw [← bottomTokens_eq D b.val (fun t _ => ((B.atEntry b).atRank t).bank)]
      exact hLegal
    have hv := hB b ⟨asked,hAsk⟩
    let t := hv.choose
    refine ⟨t.val,hv.choose_spec.2,?_⟩
    rw [(B.atEntry b).bottom_bank]
    exact ⟨t,hv.choose_spec.1,rfl⟩
  · let c := (B.atEntry b).cover_above r (hr.lt_of_ne (Ne.symm h)) asked hLegal
    exact ⟨c.choose,c.choose_spec.2,c.choose_spec.1⟩

theorem chooseHighBag_congr (B : FiniteBanks D) (hB : BottomCofinal D B)
    {b c : OccupiedEntries D} (he : b = c) (r : DegreeCode κ) (hr : θ ≤ r.value)
    (s t : SmallSubset (D.Token r) r.value)
    (hs : s.val ⊆ FiniteBucketLegal D B b r) (ht : t.val ⊆ FiniteBucketLegal D B c r)
    (hst : s = t) :
    (chooseHighBag D B hB b r hr s hs).bag = (chooseHighBag D B hB c r hr t ht).bag := by
  subst c
  subst t
  rfl

end CountedHigh

section HighGuestProfiles
variable {N : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) {G : SimpleGraph V} (e : G ↪g D.graph)
variable (B : FiniteBanks D)

def highCatalogueChoiceAt (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hB : BottomCofinal D B)
    (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → MenuCertifiedAt D e B s)
    (x : V) (hx : D.g (e x) ≤ r.value) (hrb : r.value < D.entry (e x)) :
    HighChosen D B (occupiedEntry D (e x)) r
      (guestBagsStep D e hθ hLabel r (menuPreviousBags D e B r low) x hx hrb) :=
  chooseHighBag D B hB (occupiedEntry D (e x)) r ((le_max_left _ _).trans hx) _
    (menuComponentTokens_legal D e B r low hEdge x hx hrb
      (fun z hz => hrb.trans_le (rankComponent_entry D e r x hx z hz).symm.le))

def highGuestStep (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hB : BottomCofinal D B) (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → MenuCertifiedAt D e B s) :
    MenuCertifiedAt D e B r :=
  fun x hx hrb =>
    let c := highCatalogueChoiceAt D e B hθ hLabel hEdge hB r low x hx hrb
    ⟨c.bag,c.inBank⟩

/-- The actual guest realization in the admissible catalogs, built by
well-founded recursion and choosing only covers of admissible requests. -/
def highGuestBags (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hB : BottomCofinal D B) (r : DegreeCode κ) : MenuCertifiedAt D e B r :=
  LabeledNameGraph.tokenWF.fix (highGuestStep D e B hθ hLabel hEdge hB) r

theorem highGuestBags_eq (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hB : BottomCofinal D B) (r : DegreeCode κ) :
    highGuestBags D e B hθ hLabel hEdge hB r =
      highGuestStep D e B hθ hLabel hEdge hB r
        (fun s _ => highGuestBags D e B hθ hLabel hEdge hB s) :=
  WellFounded.fix_eq _ _ _

def highGuestRaw (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hB : BottomCofinal D B) (x : V) : D.RawCopies :=
  ⟨e x,fun s h hs => (highGuestBags D e B hθ hLabel hEdge hB s x h hs).val⟩

theorem highGuestRaw_inBank (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hB : BottomCofinal D B) (x : V) (r : DegreeCode κ) (hx : D.g (e x) ≤ r.value)
    (hr : r.value < D.entry (e x)) :
    (highGuestRaw D e B hθ hLabel hEdge hB x).2 r hx hr ∈ finiteBankOf D B (e x) r :=
  (highGuestBags D e B hθ hLabel hEdge hB r x hx hr).property


variable (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
  (hEdge : GuestEdgeGuard D e) (hB : BottomCofinal D B)

def chosenHighGuest (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x)) :=
  highCatalogueChoiceAt D e B hθ hLabel hEdge hB r
    (fun s _ => highGuestBags D e B hθ hLabel hEdge hB s) x hx hrb

theorem highGuest_choice (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x)) :
    (highGuestBags D e B hθ hLabel hEdge hB r x hx hrb).val =
      (chosenHighGuest D e B hθ hLabel hEdge hB r x hx hrb).bag := by
  rw [highGuestBags_eq]
  rfl

theorem highGuest_contains (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x)) :
    exactRequestedTokens D e r
      (menuPreviousBags D e B r (fun s _ => highGuestBags D e B hθ hLabel hEdge hB s))
      (rankComponent D e r x) (fun z hz => hrb.trans_le (rankComponent_entry D e r x hx z hz).symm.le) ⊆
      (highGuestBags D e B hθ hLabel hEdge hB r x hx hrb).val.val := by
  rw [highGuest_choice]
  exact (chosenHighGuest D e B hθ hLabel hEdge hB r x hx hrb).contained

theorem highGuest_common {x y : V} (hxy : G.Adj x y) :
    D.CommonBags (highGuestRaw D e B hθ hLabel hEdge hB x)
      (highGuestRaw D e B hθ hLabel hEdge hB y) := by
  intro he r hx hxb hy hyb
  change (highGuestBags D e B hθ hLabel hEdge hB r x hx hxb).val =
    (highGuestBags D e B hθ hLabel hEdge hB r y hy hyb).val
  have hxyChoice : (chosenHighGuest D e B hθ hLabel hEdge hB r x hx hxb).bag =
      (chosenHighGuest D e B hθ hLabel hEdge hB r y hy hyb).bag := by
    unfold chosenHighGuest highCatalogueChoiceAt
    apply chooseHighBag_congr D B hB (Subtype.ext he)
    apply Subtype.ext
    exact exactRequestedTokens_congr D e r _ (rankComponent_adj_eq D e r hxy he hx hy)
      (fun z hz => hxb.trans_le (rankComponent_entry D e r x hx z hz).symm.le)
      (fun z hz => hyb.trans_le (rankComponent_entry D e r y hy z hz).symm.le)
  exact (highGuest_choice D e B hθ hLabel hEdge hB r x hx hxb).trans
    (hxyChoice.trans (highGuest_choice D e B hθ hLabel hEdge hB r y hy hyb).symm)

theorem highGuest_own {x y : V} (hxy : G.Adj x y) :
    D.OwnBagWitness (highGuestRaw D e B hθ hLabel hEdge hB x)
      (highGuestRaw D e B hθ hLabel hEdge hB y) := by
  intro hx
  let r := D.startSlot hx
  have hxr : D.g (e x) ≤ r.value := (D.startSlot_value hx).ge
  have hrb : r.value < D.entry (e x) := (D.startSlot_value hx).symm ▸ hx
  refine ⟨?_,?_⟩
  · change D.nameToken r (e y) ∈ (highGuestBags D e B hθ hLabel hEdge hB r x hxr hrb).val.val
    apply highGuest_contains D e B hθ hLabel hEdge hB r x hxr hrb
    exact Or.inl ⟨y,Or.inr (Set.mem_iUnion.mpr ⟨⟨x,rankComponent_root D e r x⟩,hxy⟩),rfl⟩
  · intro he hs
    change requestPrefix D e r
      (menuPreviousBags D e B r (fun s _ => highGuestBags D e B hθ hLabel hEdge hB s))
      y hs (hrb.trans_le he.symm.le) ∈ (highGuestBags D e B hθ hLabel hEdge hB r x hxr hrb).val.val
    apply highGuest_contains D e B hθ hLabel hEdge hB r x hxr hrb
    exact Or.inr ⟨⟨y,rankComponent_adj_mem D e r hxy he hxr hs.le,hs⟩,rfl⟩

theorem highGuest_order {x y : V} (hxy : G.Adj x y) :
    D.CrossCap (highGuestRaw D e B hθ hLabel hEdge hB x)
      (highGuestRaw D e B hθ hLabel hEdge hB y) :=
  ⟨fun h => hEdge hxy h,fun h => hEdge (G.symm.symm _ _ hxy) h⟩

/-- Actual compatible profiles in the counted rank bank, not merely an
existence of unrestricted exact descriptions. -/
def highGuestProfiles (hHigh : ∀ x, θ ≤ valency G x) (keep : Set D.RawCopies)
    (hkeep : ∀ x, highGuestRaw D e B hθ hLabel hEdge hB x ∈ keep) :
    D.GuestProfiles keep e where
  profile x := (highGuestRaw D e B hθ hLabel hEdge hB x).2
  kept := hkeep
  bottom := fun x hx => False.elim (hx.not_ge ((hLabel x).symm ▸ hHigh x))
  order := highGuest_order D e B hθ hLabel hEdge hB
  common := highGuest_common D e B hθ hLabel hEdge hB
  own := highGuest_own D e B hθ hLabel hEdge hB


end HighGuestProfiles

theorem finite_ladder_label_count {κ θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) :
    Cardinal.mk (DegreeCode κ) ≤ θ := by
  classical
  let F (d : DegreeCode κ) : θ.ord.ToType ⊕ ULift.{u} ℕ :=
    if h : d.value < θ then .inl (Ordinal.ToType.mk ⟨d.value.ord,Cardinal.ord_lt_ord.mpr h⟩)
    else .inr (ULift.up (ladderIndex θ κ d.value hSup (le_of_not_gt h) d.value_lt))
  have hF : Function.Injective F := by
    intro x y he
    apply DegreeCode.value_injective
    by_cases hx : x.value < θ <;> by_cases hy : y.value < θ
    · simp only [F,dite_eq_left hx,dite_eq_left hy,Sum.inl.injEq] at he
      have h := congrArg (fun d : θ.ord.ToType => (Ordinal.ToType.toOrd d).val.card) he
      simpa using h
    · simp [F,hx,hy] at he
    · simp [F,hx,hy] at he
    · simp only [F,dite_eq_right hx,dite_eq_right hy,Sum.inr.injEq] at he
      exact (ladderIndex_spec θ κ x.value hSup (le_of_not_gt hx) x.value_lt).symm.trans
        ((congrArg (fun n : ULift.{u} ℕ => ladderCard θ n.down) he).trans
          (ladderIndex_spec θ κ y.value hSup (le_of_not_gt hy) y.value_lt))
  refine (Cardinal.mk_le_of_injective hF).trans ?_
  simp [Cardinal.add_eq_max hθ,max_eq_left hθ]

section HighHostFromNames

variable {N I : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) (i : N → I) (b : I → Cardinal.{u})
variable (he : ∀ x, D.entry x = b (i x))

include he in
/-- One host for a fixed tuple when every guest label is at least θ.
The bottom names are still shared; the bottom subsets need only be cofinal. -/
theorem high_bank_host (hθ : ℵ₀ ≤ θ) (hI : Cardinal.mk I ≤ θ)
    (hθb : ∀ j, θ ≤ b j)
    (hN : ∀ j, Cardinal.mk {x : N | D.entry x ≤ b j} ≤ b j)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard θ j.down) = κ) :
    ∃ H : CappedGraph κ, ∀ (W : Type u) (G : SimpleGraph W) (f : G ↪g D.graph)
      (_hLabel : ∀ x, D.label (f x) = valency G x) (_hEdge : GuestEdgeGuard D f)
      (_hHigh : ∀ x, θ ≤ valency G x),
      ∃ e : G ↪g H.val.graph, PreservesValency G H.val.graph e := by
  have hb (j : OccupiedEntries D) : Cardinal.mk {z : N | D.entry z ≤ j.val} ≤ j.val := by
    obtain ⟨x,hx⟩ := j.property
    change D.entry x = j.val at hx
    rw [← hx,he x]
    exact hN (i x)
  let A := cofinalHighBanks D hθ hb hSup
  let B := A.val
  let keep : Set D.RawCopies := {x | FiniteAdmitted D B x}
  have hCopies (j : I) : Cardinal.mk {x : keep // i x.val.1 = j} ≤ b j := by
    let f (z : {x : keep // i x.val.1 = j}) : FiniteEntryCopies D B i j :=
      ⟨z.val.val,z.property,z.val.property⟩
    exact (Cardinal.mk_le_of_injective (f := f)
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : FiniteEntryCopies D B i j => z.val) h)))).trans
      (mk_finiteEntryCopies_le D B i b he hN (fun j => hθ.trans (hθb j)) hSup j)
  have hPrefix (r : Cardinal.{u}) (hr : θ ≤ r) :
      Cardinal.mk {z : keep // D.entry z.val.1 ≤ r} ≤ r :=
    D.retained_prefix_of_per_entry keep i b he hθ hI hCopies hr
  have hWhole : Cardinal.mk keep ≤ κ := by
    let f (z : keep) : {z : keep // D.entry z.val.1 ≤ κ} :=
      ⟨z,(D.entry_lt_cap z.val.1).le⟩
    exact (Cardinal.mk_le_of_injective (f := f)
      (fun _ _ h => congrArg (fun z : {z : keep // D.entry z.val.1 ≤ κ} => z.val) h)).trans
      (hPrefix κ D.theta_lt_cap.le)
  let hCard := D.mk_cappedCopy_le hWhole
  let K := D.cappedCopyGraph keep
  let iso := GraphCode.normalIso K hCard
  refine ⟨⟨GraphCode.ofGraph K hCard,fun x => ?_⟩,?_⟩
  · rw [valency_iso iso.symm]
    exact D.cappedCopy_strict (fun r hr _ => hPrefix r hr) (iso.symm x)
  · intro W G f hLabel hEdge hHigh
    let L := highGuestProfiles D f B hθ hLabel hEdge A.property hHigh keep
      (fun x r hLo hHi => highGuestRaw_inBank D f B hθ hLabel hEdge A.property x r hLo hHi)
    refine ⟨iso.toEmbedding.comp (L.embed D),fun x => ?_⟩
    exact (L.embed_preserves_valency D (fun r hr _ => hPrefix r hr) hLabel x).trans (valency_iso iso _)

end HighHostFromNames

theorem fixed_high_tuple {κ θ k p : Cardinal.{u}}
    (hκ : κ.IsSingular) (hθ : ℵ₀ ≤ θ) (hθk : θ < k) (hk : k < κ) (hkp : k = Order.succ p)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (U : ∀ i : SuccessorEntry κ k, SimpleGraph (entryScale i).ord.ToType) :
    ∃ H : CappedGraph κ, ∀ G : HighGuest κ θ,
      (∀ j, G.val.val.graph.induce (filteredLevel (graphEnumeration G.val.val.graph κ
        G.val.val.cardVertsLe) (entryScale j)) ↪g U j) → UnrootedValMode false G.val.val H.val := by
  let S := SuccessorEntry κ k
  let b := entryScale (κ := κ) (k := k)
  let P := (finiteLadderAddressPools hθ hθk.le hSup).val
  have hRank := finite_ladder_label_count hθ hSup
  have hNames (j : S) : Cardinal.mk (VertexName P κ j) ≤ b j :=
    mk_vertexName_le_finite_ladder P j hθ hθk.le hSup hRank
      (fun a h => (finiteLadderAddressPools hθ hθk.le hSup).property a j h)
  let A : NameMenu P κ := fun j => ⟨Set.univ,Cardinal.mk_univ.trans_le (hNames j)⟩
  let D := firstThinnedLabels P U A hθk hk
  let i (z : selectedNames P A) : S := z.val.1
  have he (z : selectedNames P A) : D.entry z = b (i z) := rfl
  have hI := (mk_ladder_entry_le_aleph0 hSup hθk.le).trans hθ
  have hθb (j : S) : θ ≤ b j := hθk.le.trans j.property.1
  have hN (j : S) : Cardinal.mk {z : selectedNames P A | D.entry z ≤ b j} ≤ b j :=
    mk_selected_through_le P A (hθ.trans (hθb j)) (hI.trans (hθb j))
  obtain ⟨H,hH⟩ := high_bank_host D i b he hθ hI hθb hN hSup
  refine ⟨H,fun G coord => ?_⟩
  let J := G.val.val.graph
  let F := filtrationReadbackInput J κ k p hκ hk (hθ.trans hθk.le) hkp
    G.val.val.cardVertsLe G.val.property U coord
  have hA : ∀ j, (F.requiredNames j).val ⊆ (A j).val := fun j => Set.subset_univ _
  let f : J ↪g D.graph := F.embedInSelected entryScale_injective A hA
  have hLabel : ∀ x, D.label (f x) = valency J x :=
    F.embedInSelected_label entryScale_injective A hA
  have hEdge : GuestEdgeGuard D f := by
    intro x y hxy hlt
    have hx : D.graph.Adj (f x) (f y) := f.map_adj_iff.mpr hxy
    have hj : (nameGraph P U κ).Adj (f x).val (f y).val := hx
    rcases hj with ⟨he',_⟩ | ⟨_,hd,_⟩ | ⟨h',_,_⟩
    · exact False.elim (hlt.ne (congrArg entryScale he'))
    · exact hd
    · exact False.elim (hlt.not_ge h'.le)
  obtain ⟨e,he⟩ := hH _ J f hLabel hEdge G.property
  exact ⟨e,he,fun ho => Bool.noConfusion ho⟩

theorem high_finite_ladder_C_upper {κ θ : Cardinal.{u}} (hκ : κ.IsSingular) (hθ : ℵ₀ ≤ θ)
    (hθκ : θ < κ) (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) :
    HighInternalCover κ θ (ordinaryWrhoTailMinimum κ) := by
  obtain ⟨k₀,hk₀⟩ := ordinaryWrhoTailMinimum_attained κ hκ.pos
  let p := max k₀.val θ
  let k := Order.succ p
  have hk : k < κ := hκ.isSuccLimit.succ_lt (max_lt k₀.property hθκ)
  have hθk : θ < k := (le_max_right _ _).trans_lt (Order.lt_succ _)
  have hk₀k : k₀.val ≤ k := (le_max_left _ _).trans (Order.le_succ _)
  have hCover := (orderCof_le_iff_cofinalAt _).mp hk₀.le
  obtain ⟨T,hT,hCov⟩ := ordinaryWrhoTail_cover_restrict hk₀k hCover
  have req (a : T) : ∃ H : CappedGraph κ, ∀ G : HighGuest κ θ,
      (∀ j, G.val.val.graph.induce (filteredLevel (graphEnumeration G.val.val.graph κ G.val.val.cardVertsLe)
        (entryScale j)) ↪g paddedWrhoOrdinaryGraph a.val j) →
      UnrootedValMode false G.val.val H.val :=
    fixed_high_tuple hκ hθ hθk hk rfl hSup (paddedWrhoOrdinaryGraph a.val)
  let P (a : T) := (req a).choose
  refine ⟨Set.range P,Cardinal.mk_range_le.trans hT,fun G => ?_⟩
  let E := graphEnumeration G.val.val.graph κ G.val.val.cardVertsLe
  let sz (j : SuccessorEntry κ k) :
      Cardinal.mk (filteredLevel E (entryScale j)) ≤ entryScale j :=
    mk_filteredLevel_le E ((hθ.trans hθk.le).trans j.property.1)
  let X : OrdinaryWrhoTuple κ k :=
    fun j => GraphCode.ofGraph (G.val.val.graph.induce (filteredLevel E (entryScale j))) (sz j)
  obtain ⟨a,ha,hXA⟩ := hCov X
  let y : T := ⟨a,ha⟩
  have hc (j : SuccessorEntry κ k) :
      G.val.val.graph.induce (filteredLevel E (entryScale j)) ↪g paddedWrhoOrdinaryGraph a j :=
    (SimpleGraph.Embedding.map (paddedWrhoOrdinaryEmbedding (a j)) (a j).graph).comp
      ((Classical.choice (hXA j)).comp (GraphCode.normalIso _ (sz j)).toEmbedding)
  exact ⟨P y,⟨y,rfl⟩,(req y).choose_spec G hc⟩

theorem high_finite_ladder_C {κ θ : Cardinal.{u}} (hκ : κ.IsSingular) (hθ : ℵ₀ ≤ θ)
    (hθκ : θ < κ) (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) (q : Cardinal.{u}) :
    HighInternalCover κ θ q ↔ ordinaryWrhoTailMinimum κ ≤ q := by
  refine ⟨high_finite_ladder_C_lower hκ hθ hθκ hSup,?_⟩
  intro h
  obtain ⟨F,hF,hCov⟩ := high_finite_ladder_C_upper hκ hθ hθκ hSup
  exact ⟨F,hF.trans h,hCov⟩

/-- The full Theorem 17.6.3 (uni:val:cutexact). Inequalities and equalities
are expressed for every family-size budget. In particular, no cap is moved
from the balanced or unbalanced test guests to their arbitrary receiving hosts. -/
theorem uni_val_cutexact :
    (∀ (κ : Cardinal.{u}) (_hκ : κ.IsSingular) (q : Cardinal.{u}),
      (BalancedCover κ q ↔ HighInternalCover κ κ.ord.cof q) ∧
      (BipCover κ q → BalancedCover κ q) ∧
      (κ.ord.cof ^< κ.ord.cof = κ.ord.cof →
        (BipCover κ q ↔ HighInternalCover κ κ.ord.cof q))) ∧
    (∀ (κ θ : Cardinal.{u}) (_hκ : κ.IsSingular), ℵ₀ ≤ θ →
      (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ →
      ∀ q, HighInternalCover κ θ q ↔ ordinaryWrhoTailMinimum κ ≤ q) ∧
    (∀ q, BipCover (alephOmega : Cardinal.{u}) q ↔ sparseTailNumber ≤ q) ∧
    (∀ (τ ρ : Cardinal.{u}), ℵ₀ ≤ τ → τ < alephOmega → ρ ≤ alephOmega →
      ∀ q, FewLowCover (alephOmega : Cardinal.{u}) τ ρ q ↔ omegaLowBudget ρ ≤ q) := by
  refine ⟨fun _ hκ q => ⟨balanced_iff_high hκ q,bip_cover_restrict_balanced,
    fun h => bip_iff_high hκ h q⟩,?_,bip_omega_C,fun _ _ hτ hτκ hρ q => omega_few_low_exact hτ hτκ hρ q⟩
  intro κ θ hκ hθ hSup q
  have hθκ : θ < κ := by
    have hle := le_ciSup (f := fun i : ULift.{u} ℕ => ladderCard θ i.down)
      Cardinal.bddAbove_of_small (ULift.up 1)
    have hs : Order.succ θ ≤ κ := hle.trans_eq hSup
    exact (Order.lt_succ θ).trans_le hs
  exact high_finite_ladder_C hκ hθ hθκ hSup q

#print axioms uni_val_cutexact

#print axioms high_finite_ladder_C

#print axioms high_finite_ladder_C_lower

#print axioms bip_omega_C

#print axioms omega_few_low_exact

#print axioms high_omega_C_lower

#print axioms bip_iff_high

#print axioms restoredHost
#print axioms balanced_iff_high
#print axioms mk_strict_small_le
#print axioms bip_low_independent

#print axioms cumTip_valency
#print axioms gradedHost
#print axioms balanced_threshold
#print axioms high_governs_balanced
end
end IU.Root.DegreeThreshold
