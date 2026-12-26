import MixedSupportGraph

/-!
# Descending a small left factor over a densely closed right factor

At a fixed small-factor condition p the vertex of the descended host is
the pair of p and a table giving the checked vertex forced by each
small-factor refinement, or none if it has no decided value there.
Closure on the right is used only for one table at a time. Each image
vertex of the descended embedding is a mixed name over the right factor.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
universe u

namespace MixedDescent
open Set Order Cardinal EastonGround EastonBV EastonBV.Name SparseSpectrum MixedSupport

variable {P Q V J : Type u} [Preorder P] [Preorder Q] {ν : Cardinal.{u}}
local notation "G" S => BooleanSimpleGraph (PosetRO S) V
local notation "N" S => Name (PosetRO S)

def second (p₀ : P) : Projection (P × Q) Q where
  read := Prod.snd
  mono := fun _ _ h => h.2
  lift := fun p q h => ⟨(p.1,q),⟨le_rfl,h⟩,rfl⟩
  onto := fun q => ⟨(p₀,q),rfl⟩

/-- A code agreeing exactly with the product decisions throughout the
right cone. The value none records nondecision at a given left condition. -/
def Reads (L : V → PSet.{u}) (Z : N (P × Q)) (q : Q) (f : P → Option V) : Prop :=
  ∀ p v, ∀ s ≤ q, f p = some v ↔ condition (p,s) ≤ beq Z (check (L v))

theorem Reads.mono {L : V → PSet.{u}} {Z : N (P × Q)} {q r : Q} {f : P → Option V}
    (h : Reads L Z q f) (hr : r ≤ q) : Reads L Z r f :=
  fun p v s hs => h p v s (hs.trans hr)

theorem read_dense (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (D : Q → Prop) (hd : ∀ q, ∃ d : Subtype D, d.val ≤ q)
    (hc : ClosedBelow ν (Subtype D)) (hp : #P < ν) (Z : N (P × Q)) (q : Q) :
    ∃ r ≤ q, ∃ f, Reads L Z r f := by
  classical
  let Test (p : P) (r : Q) (w : Option V) :=
    ∀ v : V, ∀ s ≤ r, w = some v ↔ condition (p,s) ≤ beq Z (check (L v))
  have mono (p : P) (r t : Q) (hrt : r ≤ t) (w : Option V) (h : Test p t w) :
      Test p r w := fun v s hs => h v s (hs.trans hrt)
  have decide (p : P) (t : Subtype D) : ∃ r ≤ t, ∃ w, Test p r.val w := by
    by_cases h : ∃ s ≤ t.val, ∃ v, condition (p,s) ≤ beq Z (check (L v))
    · obtain ⟨s,hs,v,hv⟩ := h
      obtain ⟨r,hr⟩ := hd s
      refine ⟨r,hr.trans hs,some v,?_⟩
      intro u y hy
      have h₁ : condition (p,y) ≤ beq Z (check (L v)) :=
        (condition_mono (show (p,y) ≤ (p,s) from ⟨le_rfl,hy.trans hr⟩)).trans hv
      constructor
      · intro he
        rwa [← Option.some.inj he]
      · intro h₂
        by_contra hn
        have hneq : ¬ PSet.Equiv (L v) (L u) :=
          fun e => hn (congrArg some (hL v u e))
        have hbot := (le_inf (h₁.trans_eq (beq_symm _ _)) h₂).trans (beq_trans _ _ _)
        rw [check_beq,ite_eq_right hneq] at hbot
        exact roSet_bot _ ((condition_le_iff _ _).mp hbot)
    · exact ⟨t,le_rfl,none,fun v s hs => iff_of_false (by simp)
        (fun hv => h ⟨s,hs,v,hv⟩)⟩
  obtain ⟨q₀,h₀⟩ := hd q
  obtain ⟨r,hr,h⟩ := meet_small_dense hc hp (fun p r => ∃ w, Test p r.val w)
    decide (fun p r t hrt ⟨w,hw⟩ => ⟨w,mono p t.val r.val hrt w hw⟩) q₀
  choose f hf using h
  exact ⟨r.val,(show r.val ≤ q₀.val from hr).trans h₀,f,hf⟩

abbrev Code (P V : Type u) := P × (P → Option V)

/-- A single right-factor name carries the complete decision table locally.
Only #P decisions were taken together. -/
theorem code_name (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (D : Q → Prop) (hd : ∀ q, ∃ d : Subtype D, d.val ≤ q)
    (hc : ClosedBelow ν (Subtype D)) (hp : #P < ν) (pad : Code P V ↪ V)
    (p : P) (Z : N (P × Q)) :
    ∃ W : N Q, ∀ q : Q, ∃ r ≤ q, ∃ f, Reads L Z r f ∧
      condition r ≤ beq W (check (L (pad (p,f)))) := by
  classical
  let S := {r : Q // ∃ f, Reads L Z r f}
  choose f hf using fun r : S => r.property
  let A (r : S) := condition r.val
  have hA : (⨆ r, A r) = ⊤ := by
    apply eq_top_of_all_roSet
    intro q
    apply (roSet_iSup _ _).mpr
    intro t ht
    obtain ⟨r,hr,k,hk⟩ := read_dense L hL D hd hc hp Z t
    exact ⟨r,hr,⟨r,k,hk⟩,(condition_le_iff r _).mp le_rfl⟩
  obtain ⟨B,hB,hBA,hdis⟩ := arbitrary_cover_partition A hA
  let Y (r : S) : N Q := check (L (pad (p,f r)))
  refine ⟨mix B Y,?_⟩
  intro q
  obtain ⟨s,hs,r,hr⟩ := condition_choose (le_top.trans_eq hB.symm : condition q ≤ _)
  obtain ⟨t,ht,htr⟩ := (lower_mem_double (principalDown Q r.val) s).mp
    ((condition_le_iff _ _).mp (hr.trans (hBA r))) s le_rfl
  exact ⟨t,ht.trans hs,f r,(hf r).mono htr,
    (condition_mono ht).trans (hr.trans (mix_at B Y hdis r))⟩

/-- The complete right slice agrees with the product condition. -/
theorem rightRead_iff (U : PosetRO (P × Q)) (p : P) (q : Q) :
    condition q ≤ rightRead U p ↔ condition (p,q) ≤ U := by
  rw [condition_le_iff,condition_le_iff]
  refine ⟨?_,rightRead_pos⟩
  intro h
  apply (regularize_roSet U _).mp
  rintro ⟨r,s⟩ hrs
  obtain ⟨t,ht,hu⟩ := (lower_mem_double (rightSlice U p) q).mp h s hrs.2
  exact ⟨(r,t),⟨le_rfl,ht⟩,U.val.lower (show (r,t) ≤ (p,t) from ⟨hrs.1,le_rfl⟩) hu⟩

/-- Test every common assigned refinement. No arbitrary choice of the
vertex of the original product embedding is made at p. -/
def test (H : G (P × Q)) (p : P) (f g : P → Option V) : PosetRO Q :=
  ⨅ r : Iic p, ⨅ a : {a // f r.val = some a}, ⨅ b : {b // g r.val = some b},
    rightRead (H.bit a.val b.val) r.val

private theorem edge_congr {S : Type u} [Preorder S]
    (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (H : G S) (p : S) (Z W : N S) (a b : V)
    (ha : condition p ≤ beq Z (check (L a))) (hb : condition p ≤ beq W (check (L b))) :
    condition p ≤ mem (pair Z W) (H.readGraph L) ↔ condition p ≤ H.bit a b := by
  have h := pair_congr ha hb
  rw [← ground_graphMatrix_read L hL H.bit a b]
  exact ⟨fun hm => (le_inf h hm).trans (mem_congr_item _ _ _),
    fun hm => (le_inf (h.trans_eq (beq_symm _ _)) hm).trans (mem_congr_item _ _ _)⟩

private theorem decide_label {S : Type u} [Preorder S] (L : V → PSet.{u})
    {Z : N S} {p : S} (h : condition p ≤ mem Z (check (ProofRoster V L))) :
    ∃ r ≤ p, ∃ a, condition r ≤ beq Z (check (L a)) := by
  apply condition_choose
  simpa only [ProofRoster,check,mem,weight,idx,item,top_inf_eq] using h

theorem test_iff (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (H : G (P × Q)) (p : P) (q : Q) {Z W : N (P × Q)} {f g : P → Option V}
    (hz : condition (p,q) ≤ mem Z (check (ProofRoster V L)))
    (hw : condition (p,q) ≤ mem W (check (ProofRoster V L)))
    (hf : Reads L Z q f) (hg : Reads L W q g) :
    condition q ≤ test H p f g ↔ condition (p,q) ≤ mem (pair Z W) (H.readGraph L) := by
  constructor
  · intro h
    rw [condition_le_iff]
    apply (regularize_roSet _ _).mp
    intro r hr
    obtain ⟨t,ht,a,ha⟩ := decide_label L ((condition_mono hr).trans hz)
    obtain ⟨s,hs,b,hb⟩ := decide_label L ((condition_mono (ht.trans hr)).trans hw)
    have hsp := hs.trans (ht.trans hr)
    have hsa := (condition_mono hs).trans ha
    have hfa := (hf s.1 a s.2 hsp.2).mpr hsa
    have hgb := (hg s.1 b s.2 hsp.2).mpr hb
    simp only [test,le_iInf_iff] at h
    have hh : condition q ≤ rightRead (H.bit a b) s.1 :=
      h ⟨s.1,hsp.1⟩ ⟨a,hfa⟩ ⟨b,hgb⟩
    exact ⟨s,hs.trans ht,(condition_le_iff _ _).mp
      ((edge_congr L hL H s Z W a b hsa hb).mpr
        ((rightRead_iff _ _ _).mp ((condition_mono hsp.2).trans hh)))⟩
  · intro h
    apply le_iInf
    intro r
    apply le_iInf
    intro a
    apply le_iInf
    intro b
    rw [rightRead_iff]
    exact (edge_congr L hL H (r.val,q) Z W a.val b.val
      ((hf _ _ q le_rfl).mp a.property) ((hg _ _ q le_rfl).mp b.property)).mp
      ((condition_mono (show (r.val,q) ≤ (p,q) from ⟨r.property,le_rfl⟩)).trans h)

theorem distinct_codes (L : V → PSet.{u}) {p : P} {q : Q}
    {Z W : N (P × Q)} {f g : P → Option V}
    (hz : condition (p,q) ≤ mem Z (check (ProofRoster V L)))
    (hne : condition (p,q) ≤ (beq Z W)ᶜ)
    (hf : Reads L Z q f) (hg : Reads L W q g) : f ≠ g := by
  rintro rfl
  obtain ⟨r,hr,v,hv⟩ := decide_label L hz
  have hw := (hg r.1 v r.2 hr.2).mp ((hf r.1 v r.2 hr.2).mpr hv)
  have he := (le_inf hv (hw.trans_eq (beq_symm _ _))).trans (beq_trans _ _ _)
  exact roSet_bot r ((condition_le_iff _ _).mp
    ((le_inf he ((condition_mono hr).trans hne)).trans inf_compl_eq_bot.le))

theorem test_symm (H : G (P × Q)) (p : P) (f g : P → Option V) :
    test H p f g = test H p g f := by
  unfold test
  apply iInf_congr
  intro r
  rw [iInf_comm]
  exact iInf_congr fun b => iInf_congr fun a => congrArg (fun U => rightRead U r.val)
    (H.symm a.val b.val)

/-- The condition-partition host over Q, on complete ground tables. -/
def partitionGraph (H : G (P × Q)) : BooleanSimpleGraph (PosetRO Q) (Code P V) := by
  classical
  refine ⟨fun x y => if x ≠ y ∧ x.1 = y.1 then test H x.1 x.2 y.2 else ⊥,?_,?_⟩
  · intro x y
    by_cases h : x ≠ y ∧ x.1 = y.1
    · rw [ite_eq_left h,ite_eq_left ⟨Ne.symm h.1,h.2.symm⟩,h.2,test_symm]
    · rw [ite_eq_right h,ite_eq_right (fun e => h ⟨Ne.symm e.1,e.2.symm⟩)]
  · intro x
    exact ite_eq_right fun e => e.1 rfl

def host (p₀ : P) (pad : Code P V ↪ V) (H : G (P × Q)) : G Q :=
  let _ : Nonempty (Code P V) := ⟨(p₀,fun _ => none)⟩
  (partitionGraph H).relabel (Function.invFun pad)

theorem host_read (p₀ : P) (pad : Code P V ↪ V) (H : G (P × Q))
    (p : P) (f g : P → Option V) (hne : f ≠ g) :
    (host p₀ pad H).bit (pad (p,f)) (pad (p,g)) = test H p f g := by
  classical
  let _ : Nonempty (Code P V) := ⟨(p₀,fun _ => none)⟩
  change (partitionGraph H).bit (Function.invFun pad (pad (p,f)))
    (Function.invFun pad (pad (p,g))) = _
  rw [Function.leftInverse_invFun pad.injective,Function.leftInverse_invFun pad.injective]
  exact ite_eq_left ⟨fun h => hne (congrArg Prod.snd h),rfl⟩

private theorem dense_le {p : Q} {U : PosetRO Q}
    (h : ∀ r ≤ p, ∃ s ≤ r, condition s ≤ U) : condition p ≤ U := by
  apply (condition_le_iff _ _).mpr
  apply (regularize_roSet U p).mp
  intro r hr
  obtain ⟨s,hs,hu⟩ := h r hr
  exact ⟨s,hs,(condition_le_iff _ _).mp hu⟩

private theorem meet_of_dense_iff {q : Q} {A B : PosetRO Q}
    (h : ∀ s ≤ q, ∃ t ≤ s, ∀ r ≤ t, condition r ≤ A ↔ condition r ≤ B) :
    condition q ⊓ A = condition q ⊓ B := by
  apply meet_of_forces
  intro t ht
  constructor
  · intro ha
    apply dense_le
    intro s hs
    obtain ⟨r,hr,he⟩ := h s (hs.trans ht)
    exact ⟨r,hr,(he r le_rfl).mp ((condition_mono (hr.trans hs)).trans ha)⟩
  · intro hb
    apply dense_le
    intro s hs
    obtain ⟨r,hr,he⟩ := h s (hs.trans ht)
    exact ⟨r,hr,(he r le_rfl).mpr ((condition_mono (hr.trans hs)).trans hb)⟩

private theorem label_apart {S : Type u} [Preorder S]
    (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    {s : S} {X Y : N S} {a b : V}
    (ha : condition s ≤ beq X (check (L a))) (hb : condition s ≤ beq Y (check (L b)))
    (hne : a ≠ b) : condition s ≤ (beq X Y)ᶜ := by
  classical
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have he : condition s ⊓ beq X Y ≤ beq (check (L a)) (check (L b)) :=
    (le_inf ((le_inf (inf_le_left.trans (ha.trans_eq (beq_symm _ _))) inf_le_right).trans
      (beq_trans _ _ _)) (inf_le_left.trans hb)).trans (beq_trans _ _ _)
  rw [check_beq,ite_eq_right (fun e => hne (hL _ _ e))] at he
  exact he

private theorem iff_of_meet {S : Type u} [Preorder S] {A B C U : PosetRO S}
    (h : C ⊓ A = C ⊓ B) (hc : U ≤ C) : U ≤ A ↔ U ≤ B := by
  constructor
  · intro ha
    exact ((le_inf hc ha).trans_eq h).trans inf_le_right
  · intro hb
    exact ((le_inf hc hb).trans_eq h.symm).trans inf_le_right

/-- The two tables may be decided on different right extensions. A further
common extension suffices to compare a pair of vertices or one edge. -/
theorem descend_embedding (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (D : Q → Prop) (hd : ∀ q, ∃ d : Subtype D, d.val ≤ q)
    (hc : ClosedBelow ν (Subtype D)) (hp : #P < ν) (pad : Code P V ↪ V)
    (p₀ : P) (p : P) (q : Q) (F : G Q) (H : G (P × Q)) (Z : V → N (P × Q))
    (h : LocalNamedEmbedding L (p,q) ((second p₀).graph F) H Z) :
    ∃ W : V → N Q, LocalNamedEmbedding L q F (host p₀ pad H) W := by
  classical
  obtain ⟨hZ,hI,hE⟩ := h
  choose W hW using fun x => code_name L hL D hd hc hp pad p (Z x)
  let tag (f : P → Option V) := pad (p,f)
  have together (x y : V) (s : Q) : ∃ t ≤ s, ∃ f g, Reads L (Z x) t f ∧ Reads L (Z y) t g ∧
      condition t ≤ beq (W x) (check (L (tag f))) ∧ condition t ≤ beq (W y) (check (L (tag g))) := by
    obtain ⟨r,hr,f,hf,hx⟩ := hW x s
    obtain ⟨t,ht,g,hg,hy⟩ := hW y r
    exact ⟨t,ht.trans hr,f,g,hf.mono ht,hg,(condition_mono ht).trans hx,hy⟩
  have smaller (t : Q) (ht : t ≤ q) : condition (p,t) ≤ condition (p,q) :=
    condition_mono (show (p,t) ≤ (p,q) from ⟨le_rfl,ht⟩)
  refine ⟨W,?_,?_,?_⟩
  · intro x
    apply dense_le
    intro s _
    obtain ⟨r,hr,f,_,hw⟩ := hW x s
    have hmem : mem (check (L (tag f)) : N Q) (check (ProofRoster V L)) = ⊤ := by
      rw [check_mem_exact,ProofRoster,ite_eq_left (PSet.Mem.mk L (tag f))]
    exact ⟨r,hr,(le_inf (hw.trans_eq (beq_symm _ _)) (le_top.trans_eq hmem.symm)).trans
      (mem_congr_item _ _ _)⟩
  · intro x y hxy
    apply dense_le
    intro s hs
    obtain ⟨t,ht,f,g,hf,hg,hx,hy⟩ := together x y s
    have hle := smaller t (ht.trans hs)
    have hfg := distinct_codes L (hle.trans (hZ x)) (hle.trans (hI x y hxy)) hf hg
    exact ⟨t,ht,label_apart L hL hx hy (fun e => hfg (congrArg Prod.snd (pad.injective e)))⟩
  · intro x y
    apply meet_of_dense_iff
    intro s hs
    obtain ⟨t,ht,f,g,hf,hg,hx,hy⟩ := together x y s
    refine ⟨t,ht,?_⟩
    intro r hr
    have hle := smaller r (hr.trans (ht.trans hs))
    rcases eq_or_ne x y with he | hne
    · subst y
      rw [edge_congr L hL _ r _ _ (tag f) (tag f) ((condition_mono hr).trans hx)
        ((condition_mono hr).trans hx),F.loopless,BooleanSimpleGraph.loopless]
    have hfg := distinct_codes L (hle.trans (hZ x)) (hle.trans (hI x y hne))
      (hf.mono hr) (hg.mono hr)
    rw [edge_congr L hL _ r _ _ (tag f) (tag g) ((condition_mono hr).trans hx)
      ((condition_mono hr).trans hy),host_read p₀ pad H p f g hfg,
      test_iff L hL H p r (hle.trans (hZ x)) (hle.trans (hZ y)) (hf.mono hr) (hg.mono hr)]
    exact ((second p₀).read_condition (p,r) (F.bit x y)).symm.trans (iff_of_meet (hE x y) hle)


omit [Preorder P] in
theorem code_bound (hV : ℵ₀ ≤ #V) (hPV : #P ≤ #V) (hpow : #V ^ #P = #V) :
    #(Code P V) ≤ #V := by
  have hopt : #(Option V) = #V := by
    rw [mk_option,add_eq_left hV (one_lt_aleph0.le.trans hV)]
  have hfun : #(P → Option V) = #V := by rw [mk_arrow,lift_id,lift_id,hopt,hpow]
  rw [Code,mk_prod,lift_id,lift_id,hfun]
  exact (mul_le_mul' hPV le_rfl).trans_eq (Cardinal.mul_eq_self hV)

/-- Actual small-factor descent. The same ground list length J is kept
at the right component of the original condition, including when the
assignments for different vertices are never simultaneously decided. -/
theorem cover_descent (L : V → PSet.{u}) (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (D : Q → Prop) (hd : ∀ q, ∃ d : Subtype D, d.val ≤ q)
    (hc : ClosedBelow ν (Subtype D)) (hp : #P < ν)
    (hV : ℵ₀ ≤ #V) (hPV : #P ≤ #V) (hpow : #V ^ #P = #V)
    (p₀ : P × Q) (h : BelowBooleanCover L J p₀) :
    BelowBooleanCover L J p₀.2 := by
  classical
  obtain ⟨pad⟩ := (Cardinal.le_def _ _).mp (code_bound hV hPV hpow)
  obtain ⟨H,hH⟩ := h
  refine ⟨fun j => host p₀.1 pad (H j),?_⟩
  intro F q hq
  obtain ⟨⟨r,s⟩,hrs,j,Z,hZ⟩ :=
    hH ((second p₀.1).graph F) (p₀.1,q) ⟨le_rfl,hq⟩
  exact ⟨s,hrs.2,j,descend_embedding L hL D hd hc hp pad p₀.1 r s F (H j) Z hZ⟩

/-- The successor-cardinal descent for an arbitrary system of distinct
ground labels, with arguments matching the corresponding ascent. -/
theorem small_factor_descent (L : V → PSet.{u})
    (hL : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    (D : Q → Prop) (hd : ∀ q, ∃ d : Subtype D, d.val ≤ q)
    (hc : ClosedBelow ν (Subtype D)) (hs : #P < ν)
    (hν : ℵ₀ ≤ ν) (hV : #V = succ ν)
    (hp : succ ν ^ #P = succ ν) (p : P × Q)
    (h : BelowBooleanCover L J p) : BelowBooleanCover L J p.2 := by
  refine cover_descent L hL D hd hc hs ?_ ?_ ?_ p h
  · exact (hν.trans (le_succ _)).trans_eq hV.symm
  · exact (hs.le.trans (le_succ _)).trans_eq hV.symm
  · rwa [hV]

/-- The precise successor-cardinal domain used at the isolated coordinate. -/
theorem successor_descent (D : Q → Prop) (hd : ∀ q, ∃ d : Subtype D, d.val ≤ q)
    (hc : ClosedBelow ν (Subtype D)) (hp : #P < ν)
    (hν : ℵ₀ ≤ ν) (hpow : succ ν ^ #P = succ ν)
    (p₀ : P × Q) (h : BelowBooleanCover (ordLabel (succ ν).ord) J p₀) :
    BelowBooleanCover (ordLabel (succ ν).ord) J p₀.2 :=
  small_factor_descent _ (ordLabel_inj _) D hd hc hp hν (mk_ord_toType _) hpow p₀ h

end MixedDescent
end
