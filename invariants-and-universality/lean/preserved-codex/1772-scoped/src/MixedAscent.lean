import MixedSupportGraph

/-!
# Ascent from an isolated coordinate through a small ground factor

For a graph in RO(P × Q), its p-th section in RO(Q) records where
the product edge is forced with first coordinate p. A Q-cover of the
section graph gives a named image for every pair (p,x). Closure on
dense Q-data decides each short row of such images locally. The choices
for different x need not be decided on one common condition. Mixing
their tuple codes gives an actual W-name assignment into the tuple host.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
universe u
namespace MixedAscent
open Cardinal Set EastonGround EastonBV EastonBV.Name SparseSpectrum MixedSupport
variable {P Q V J : Type u} [Preorder P] [Preorder Q]

/-- Horizontal section of an actual regular-open event. -/
def slice (D : PosetRO (P × Q)) (p : P) : PosetRO Q :=
  ⟨⟨{q | (p,q) ∈ roSet D},fun _ _ h => D.val.lower (show (p,_) ≤ (p,_) from ⟨le_rfl,h⟩)⟩,by
    unfold Heyting.IsRegular
    ext q
    apply (lower_mem_double _ _).trans
    constructor
    · intro h
      apply (regularize_roSet D (p,q)).1
      intro s hs
      obtain ⟨r,hr,hD⟩ := h s.2 hs.2
      exact ⟨(s.1,r),⟨le_rfl,hr⟩,D.val.lower
        (show (s.1,r) ≤ (p,r) from ⟨hs.1,le_rfl⟩) hD⟩
    · intro h r hr
      exact ⟨r,le_rfl,D.val.lower (show (p,r) ≤ (p,q) from ⟨le_rfl,hr⟩) h⟩⟩

theorem slice_condition (D : PosetRO (P × Q)) (p : P) (q : Q) :
    condition q ≤ slice D p ↔ condition (p,q) ≤ D := by
  rw [condition_le_iff,condition_le_iff]
  rfl

theorem slice_eq (D : PosetRO (P × Q)) (p : P) :
    slice D p = ⨆ q : {q : Q // condition (p,q) ≤ D}, condition q.val := by
  apply le_antisymm
  · intro q hq
    exact (condition_le_iff _ _).mp (le_iSup_of_le
      (⟨q,(condition_le_iff _ _).mpr hq⟩ : {q : Q // condition (p,q) ≤ D}) le_rfl)
  · exact iSup_le fun q => (slice_condition D p q).mpr q.property

theorem slice_bot (p : P) : slice (⊥ : PosetRO (P × Q)) p = ⊥ := by
  apply bot_unique
  intro q hq
  exact (roSet_bot (p,q) hq).elim

def sectionGraph (F : BooleanSimpleGraph (PosetRO (P × Q)) V) :
    BooleanSimpleGraph (PosetRO Q) (P × V) := by
  classical
  refine ⟨fun s t => if s.1 = t.1 then slice (F.bit s.2 t.2) s.1 else ⊥,?_,?_⟩
  · intro s t
    by_cases h : s.1 = t.1
    · rw [ite_eq_left h,ite_eq_left h.symm,F.symm,h]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  · intro s
    rw [ite_eq_left rfl,F.loopless,slice_bot]

omit [Preorder P] in
theorem decide_row {ν : Cardinal.{u}} (D : Q → Prop)
    (hd : ∀ q, ∃ r : Subtype D, r.val ≤ q) (hc : ClosedBelow ν (Subtype D))
    (hs : #P < ν) (F : P → V → PosetRO Q) (q : Q)
    (h : ∀ i, condition q ≤ ⨆ x, F i x) :
    ∃ r ≤ q, ∃ f : P → V, ∀ i, condition r ≤ F i (f i) := by
  obtain ⟨q₀,h₀⟩ := hd q
  let E (i : P) (s : Iic q₀) := ∃ x, condition s.val.val ≤ F i x
  have he (i : P) (s : Iic q₀) : ∃ r ≤ s, E i r := by
    have hsq : s.val.val ≤ q := (show s.val.val ≤ q₀.val from s.property).trans h₀
    obtain ⟨t,ht,x,hx⟩ := condition_choose ((condition_mono hsq).trans (h i))
    obtain ⟨r,hr⟩ := hd t
    have hrs : r ≤ s.val := hr.trans ht
    exact ⟨⟨r,hrs.trans s.property⟩,hrs,x,(condition_mono hr).trans hx⟩
  have hop (i : P) {s r : Iic q₀} (hr : r ≤ s) : E i s → E i r := by
    rintro ⟨x,hx⟩
    exact ⟨x,(condition_mono (show r.val.val ≤ s.val.val from hr)).trans hx⟩
  obtain ⟨r,_,hr⟩ := meet_small_dense (ShelahDensity.below_closed hc q₀) hs E he
    (fun i _ _ hle => hop i hle) ⟨q₀,le_rfl⟩
  choose f hf using hr
  exact ⟨r.val.val,(show r.val.val ≤ q₀.val from r.property).trans h₀,f,hf⟩

section Product
variable [Nonempty P] [Nonempty Q]

def left (P Q : Type u) [Preorder P] [Preorder Q] [Nonempty Q] : Projection (P × Q) P where
  read := Prod.fst
  mono := fun _ _ h => h.1
  lift x p h := ⟨(p,x.2),⟨h,le_rfl⟩,rfl⟩
  onto p := ⟨(p,Classical.choice inferInstance),rfl⟩

def right (P Q : Type u) [Preorder P] [Preorder Q] [Nonempty P] : Projection (P × Q) Q where
  read := Prod.snd
  mono := fun _ _ h => h.2
  lift x q h := ⟨(x.1,q),⟨le_rfl,h⟩,rfl⟩
  onto q := ⟨(Classical.choice inferInstance,q),rfl⟩

def assemble (a : P → PosetRO Q) : PosetRO (P × Q) :=
  ⨆ p, (left P Q).pull (condition p) ⊓ (right P Q).pull (a p)

theorem reconstruct (D : PosetRO (P × Q)) : assemble (slice D) = D := by
  apply le_antisymm
  · apply iSup_le
    intro p z hz
    obtain ⟨ha,hb⟩ := (roSet_inf _ _ _).mp hz
    apply (regularize_roSet D z).mp
    intro r hr
    obtain ⟨s,hs,hsp⟩ := (lower_mem_double (principalDown P p) z.1).mp ha r.1 hr.1
    exact ⟨(s,r.2),⟨hs,le_rfl⟩,D.val.lower (show (s,r.2) ≤ (p,z.2) from ⟨hsp,hr.2⟩) hb⟩
  · intro z hz
    apply (condition_le_iff _ _).mp
    apply le_iSup_of_le z.1
    exact le_inf (((left P Q).read_condition z _).mpr le_rfl)
      (((right P Q).read_condition z _).mpr ((condition_le_iff _ _).mpr hz))

theorem assemble_congr {a b : P → PosetRO Q} {c : PosetRO Q}
    (h : ∀ p, c ⊓ a p = c ⊓ b p) :
    (right P Q).pull c ⊓ assemble a = (right P Q).pull c ⊓ assemble b := by
  unfold assemble
  rw [inf_iSup_eq,inf_iSup_eq]
  apply iSup_congr
  intro p
  exact contextMeet rfl (congrArg (right P Q).pull (h p))

def tupleHost (T : (P → V) ≃ V) (H : BooleanSimpleGraph (PosetRO Q) V) :
    BooleanSimpleGraph (PosetRO (P × Q)) V where
  bit a b := assemble (fun p => H.bit (T.symm a p) (T.symm b p))
  symm a b := congrArg assemble (funext fun p => H.symm (T.symm a p) (T.symm b p))
  loopless a := by
    apply bot_unique
    apply iSup_le
    intro p
    simp only [H.loopless,Projection.pull_bot,inf_bot_eq,le_refl]

theorem tuple_bit (T : (P → V) ≃ V) (H : BooleanSimpleGraph (PosetRO Q) V)
    (f g : P → V) :
    (tupleHost T H).bit (T f) (T g) = assemble (fun p => H.bit (f p) (g p)) := by
  simp only [tupleHost,Equiv.symm_apply_apply]

end Product

/-- Truth on a dense set below p suffices for truth below p. -/
theorem local_dense {p : Q} {d : PosetRO Q}
    (h : ∀ r ≤ p, ∃ s ≤ r, condition s ≤ d) : condition p ≤ d := by
  apply (condition_le_iff _ _).mpr
  apply (regularize_roSet d p).mp
  intro r hr
  obtain ⟨s,hs,h'⟩ := h r hr
  exact ⟨s,hs,(condition_le_iff _ _).mp h'⟩

theorem local_equal {p : Q} {d e : PosetRO Q}
    (h : ∀ r ≤ p, ∃ s ≤ r, condition s ⊓ d = condition s ⊓ e) :
    condition p ⊓ d = condition p ⊓ e := by
  apply meet_of_forces
  intro r hr
  constructor
  · intro hd
    apply local_dense
    intro s hs
    obtain ⟨t,ht,he⟩ := h s (hs.trans hr)
    exact ⟨t,ht,(le_inf le_rfl ((condition_mono (ht.trans hs)).trans hd)).trans
      (he.le.trans inf_le_right)⟩
  · intro he
    apply local_dense
    intro s hs
    obtain ⟨t,ht,hd⟩ := h s (hs.trans hr)
    exact ⟨t,ht,(le_inf le_rfl ((condition_mono (ht.trans hs)).trans he)).trans
      (hd.ge.trans inf_le_right)⟩

theorem read_vertex_pair (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (H : BooleanSimpleGraph (PosetRO Q) V)
    {a b : V} {z w : Name (PosetRO Q)} {c : PosetRO Q}
    (hz : c ≤ beq z (check (L a))) (hw : c ≤ beq w (check (L b))) :
    c ⊓ mem (pair z w) (H.readGraph L) = c ⊓ H.bit a b := by
  have h := pair_congr hz hw
  rw [BooleanSimpleGraph.readGraph,← ground_graphMatrix_read L hL H.bit a b]
  apply le_antisymm
  · exact le_inf inf_le_left ((le_inf (inf_le_left.trans h) inf_le_right).trans
      (mem_congr_item _ _ _))
  · rw [beq_symm] at h
    exact le_inf inf_le_left ((le_inf (inf_le_left.trans h) inf_le_right).trans
      (mem_congr_item _ _ _))

theorem impossible {q : Q} {a : PosetRO Q} (h : condition q ≤ a)
    (h' : condition q ≤ aᶜ) : False :=
  roSet_bot q ((condition_le_iff _ _).mp ((le_inf h h').trans_eq inf_compl_eq_bot))

theorem different (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    {a b : V} (hne : a ≠ b) {z w : Name (PosetRO Q)} {c : PosetRO Q}
    (hz : c ≤ beq z (check (L a))) (hw : c ≤ beq w (check (L b))) :
    c ≤ (beq z w)ᶜ := by
  classical
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have h : c ⊓ beq z w ≤ beq (check (L a)) (check (L b)) := by
    exact (le_inf ((le_inf (inf_le_left.trans (hz.trans_eq (beq_symm _ _))) inf_le_right).trans
      (beq_trans _ _ _)) (inf_le_left.trans hw)).trans (beq_trans _ _ _)
  rwa [check_beq,ite_eq_right (fun he => hne (hL a b he))] at h

variable {ν : Cardinal.{u}}

/-- One actual W-name over P × Q codes a P-row of Q-names. Any
refinement of the relevant right context can decide the row. -/
theorem tuple_name [Nonempty P] (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (D : Q → Prop) (hd : ∀ q, ∃ r : Subtype D, r.val ≤ q)
    (hc : ClosedBelow ν (Subtype D)) (hs : #P < ν) (T : (P → V) ≃ V)
    (Z : P → Name (PosetRO Q)) (q : Q)
    (hZ : ∀ p, condition q ≤ mem (Z p) (check (ProofRoster V L))) :
    ∃ w : Name (PosetRO (P × Q)), ∀ r ≤ q, ∃ s ≤ r, ∃ f : P → V,
      (∀ p, condition s ≤ beq (Z p) (check (L (f p)))) ∧
      ∀ a : P, condition (a,s) ≤ beq w (check (L (T f))) := by
  classical
  let E (p : P) (x : V) := beq (Z p) (check (L x))
  let B (f : P → V) := ⨅ p, E p (f p)
  let π := right P Q
  have dis (f g : P → V) (hne : f ≠ g) : Disjoint (π.pull (B f)) (π.pull (B g)) := by
    obtain ⟨p,hp⟩ : ∃ p, f p ≠ g p := Function.ne_iff.mp hne
    have h : B f ⊓ B g ≤ beq (check (L (f p))) (check (L (g p))) :=
      (le_inf (inf_le_left.trans ((iInf_le (fun i => E i (f i)) p).trans_eq
        (beq_symm _ _))) (inf_le_right.trans (iInf_le (fun i => E i (g i)) p))).trans
        (beq_trans _ _ _)
    rw [check_beq,ite_eq_right (fun he => hp (hL _ _ he))] at h
    apply disjoint_iff_inf_le.mpr
    rw [← π.pull_inf,← π.pull_bot]
    exact π.pull_le_pull.mpr h
  let code (f : P → V) : Name (PosetRO (P × Q)) := check (L (T f))
  refine ⟨mix (fun f => π.pull (B f)) code,fun r hr => ?_⟩
  have ht (p : P) : condition r ≤ ⨆ x, E p x := by
    have h := (condition_mono hr).trans (hZ p)
    simpa only [ProofRoster,check,mem,weight,idx,item,top_inf_eq,E] using h
  obtain ⟨s,hs',f,hf⟩ := decide_row D hd hc hs E r ht
  exact ⟨s,hs',f,hf,fun a => ((π.read_condition (a,s) (B f)).mpr (le_iInf hf)).trans
    (mix_at (fun f => π.pull (B f)) code dis f)⟩


/-- Assemble the named embedding into one tuple host. In particular the
joint condition for x and y is only used locally in the proof of the
adjacency equation. No t-sized simultaneous decision is required. -/
theorem tuple_embedding [Nonempty P] [Nonempty Q] (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (D : Q → Prop) (hd : ∀ q, ∃ r : Subtype D, r.val ≤ q)
    (hc : ClosedBelow ν (Subtype D)) (hs : #P < ν) (T : (P → V) ≃ V)
    (F : BooleanSimpleGraph (PosetRO (P × Q)) V) (H : BooleanSimpleGraph (PosetRO Q) V)
    (p : P) (q : Q) (Z : P → V → Name (PosetRO Q))
    (hV : ∀ a x, condition q ≤ mem (Z a x) (check (ProofRoster V L)))
    (hI : ∀ a x y, x ≠ y → condition q ≤ (beq (Z a x) (Z a y))ᶜ)
    (hE : ∀ a x y, condition q ⊓ slice (F.bit x y) a =
      condition q ⊓ mem (pair (Z a x) (Z a y)) (H.readGraph L)) :
    ∃ W, LocalNamedEmbedding L (p,q) F (tupleHost T H) W := by
  choose W hw using fun x => tuple_name L hL D hd hc hs T (fun a => Z a x) q (fun a => hV a x)
  refine ⟨W,?_,?_,?_⟩
  · intro x
    apply local_dense
    intro r hr
    obtain ⟨s,hs',f,_,hf⟩ := hw x r.2 hr.2
    refine ⟨(r.1,s),⟨le_rfl,hs'⟩,?_⟩
    change condition (r.1,s) ≤ ⨆ a : V, ⊤ ⊓ beq (W x) (check (L a))
    exact le_iSup_of_le (T f) (by rw [top_inf_eq]; exact hf _)
  · intro x y hxy
    apply local_dense
    intro r hr
    obtain ⟨s,hs',f,hf,hf'⟩ := hw x r.2 hr.2
    obtain ⟨u,hu,g,hg,hg'⟩ := hw y s (hs'.trans hr.2)
    have hne : T f ≠ T g := by
      intro he
      have he' := T.injective he
      subst g
      have heq : condition u ≤ beq (Z p x) (Z p y) :=
        (le_inf ((condition_mono hu).trans (hf p)) ((hg p).trans_eq (beq_symm _ _))).trans
          (beq_trans _ _ _)
      exact impossible heq ((condition_mono (hu.trans (hs'.trans hr.2))).trans (hI p x y hxy))
    exact ⟨(r.1,u),⟨le_rfl,hu.trans hs'⟩,different L hL hne
      ((condition_mono (show (r.1,u) ≤ (r.1,s) from ⟨le_rfl,hu⟩)).trans (hf' r.1)) (hg' r.1)⟩
  · intro x y
    apply local_equal
    intro r hr
    obtain ⟨s,hs',f,hf,hf'⟩ := hw x r.2 hr.2
    obtain ⟨u,hu,g,hg,hg'⟩ := hw y s (hs'.trans hr.2)
    have hsec (a : P) : condition u ⊓ slice (F.bit x y) a = condition u ⊓ H.bit (f a) (g a) :=
      (meet_shrink (condition_mono (hu.trans (hs'.trans hr.2))) (hE a x y)).trans
        (read_vertex_pair L hL H ((condition_mono hu).trans (hf a)) (hg a))
    have hasm := assemble_congr (a := slice (F.bit x y))
      (b := fun a => H.bit (f a) (g a)) hsec
    rw [reconstruct] at hasm
    refine ⟨(r.1,u),⟨le_rfl,hu.trans hs'⟩,?_⟩
    rw [read_vertex_pair L hL (tupleHost T H)
      ((condition_mono (show (r.1,u) ≤ (r.1,s) from ⟨le_rfl,hu⟩)).trans (hf' r.1))
      (hg' r.1),tuple_bit]
    exact meet_shrink (((right P Q).read_condition (r.1,u) (condition u)).mpr le_rfl) hasm

/-- Every family budget ascends from Q to the product. -/
theorem cover_ascent [Nonempty V] (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (D : Q → Prop) (hd : ∀ q, ∃ r : Subtype D, r.val ≤ q)
    (hc : ClosedBelow ν (Subtype D)) (hs : #P < ν)
    (hsmall : #(P × V) ≤ #V) (htuple : #(P → V) = #V)
    (p : P × Q) (h : BelowBooleanCover L J p.2) :
    BelowBooleanCover L J p := by
  classical
  let : Nonempty P := ⟨p.1⟩
  let : Nonempty Q := ⟨p.2⟩
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hsmall
  obtain ⟨T⟩ := Cardinal.eq.mp htuple
  obtain ⟨U,hU⟩ := h
  refine ⟨fun j => tupleHost T (U j),fun F r hr => ?_⟩
  let guest := (sectionGraph F).relabel (Function.invFun e)
  obtain ⟨q,hq,j,Z,hV,hI,hE⟩ := hU guest r.2 hr.2
  let W (a : P) (x : V) := Z (e (a,x))
  refine ⟨(r.1,q),⟨le_rfl,hq⟩,j,tuple_embedding L hL D hd hc hs T F (U j) r.1 q W
    (fun _ _ => hV _) (fun a x y hxy => hI (e (a,x)) (e (a,y))
      (fun he => hxy (congrArg Prod.snd (e.injective he)))) ?_⟩
  intro a x y
  have he := hE (e (a,x)) (e (a,y))
  have he' : guest.bit (e (a,x)) (e (a,y)) = slice (F.bit x y) a := by
    change (sectionGraph F).bit (Function.invFun e (e (a,x))) (Function.invFun e (e (a,y))) = _
    rw [Function.leftInverse_invFun e.injective _,Function.leftInverse_invFun e.injective _]
    exact ite_eq_left rfl
  rw [he'] at he
  exact he

/-- The isolated-coordinate ascent at the printed successor t = ν⁺.
Closure is only required on dense Q-data in the ground universe. -/
theorem small_factor_ascent (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (D : Q → Prop) (hd : ∀ q, ∃ r : Subtype D, r.val ≤ q)
    (hc : ClosedBelow ν (Subtype D)) (hs : #P < ν)
    (hν : ℵ₀ ≤ ν) (hV : #V = Order.succ ν)
    (hp : (Order.succ ν) ^ #P = Order.succ ν) (p : P × Q)
    (h : BelowBooleanCover L J p.2) : BelowBooleanCover L J p := by
  have ht := hν.trans (Order.le_succ _)
  let : Nonempty V := mk_ne_zero_iff.mp (hV.trans_ne (aleph0_pos.trans_le ht).ne')
  refine cover_ascent L hL D hd hc hs ?_ ?_ p h
  · rw [mk_prod,lift_id,lift_id,hV]
    exact (mul_le_mul' (hs.le.trans (Order.le_succ _)) le_rfl).trans_eq (Cardinal.mul_eq_self ht)
  · rw [mk_arrow,lift_id,lift_id,hV,hp]

/-- Specialization to the public checked ordinal roster. -/
theorem successor_ascent (D : Q → Prop) (hd : ∀ q, ∃ r : Subtype D, r.val ≤ q)
    (hc : ClosedBelow ν (Subtype D)) (hs : #P < ν)
    (hν : ℵ₀ ≤ ν) (hp : (Order.succ ν) ^ #P = Order.succ ν) (p : P × Q)
    (h : BelowBooleanCover (ordLabel (Order.succ ν).ord) J p.2) :
    BelowBooleanCover (ordLabel (Order.succ ν).ord) J p :=
  small_factor_ascent _ (ordLabel_inj _) D hd hc hs hν (mk_ord_toType _) hp p h

end MixedAscent
