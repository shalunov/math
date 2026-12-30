import YuFixedNull
import RR.ModelCover
import RR.ModelJointLaw
import RR.ModelDensity
import RR.ModelContract
import YuProgram

/-!
# Attaining tapes in a model of ZF

This file uses the model's own words, counts, and ordinal-valued program
indices. The strict dyadic gap below one is a bound on the open complement.
-/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.AttainmentInternal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

variable {T X W r : Real M} {a b : Fn M} {j n m : N M}

def Lives (T : Real M) (n : N M) (r : Real M) :=
  ¬ stage (Exit.treeOpen T) 0 n r

theorem livesR (T : Real M) (n : N M) : Region M (Lives T n) :=
  fun x => (stageR _ _ _ x).neg

theorem livesL (T : Real M) (n : N M) : Local n (Lives T n) :=
  fun r s h u v => u (stageL _ _ _ s r (fun i hi => (h i hi).symm) v)

theorem lives_iff (T : Real M) (n : N M) (r : Real M) :
    Lives T n r ↔ ∀ k, k < S n → ¬ bit T (Cyl r k) = 0 := by
  constructor
  · intro h k l g
    exact h ⟨Cyl r k,by rw [Cyl,lo_tab]; exact ltS.mp l,
      (Exit.tree_word _ _).mpr (by rwa [Exit.canon_cyl]),own _ _⟩
  rintro v ⟨w,l,h,e⟩
  apply v (lo w) (ltS.mpr l)
  rw [← cyl_eq ((sample_mem w).same e)]
  exact (Exit.tree_word _ _).mp h

theorem livesPC (u : TLe T X) (d : Computes (bit X) a) (v : Computes (bit X) b) :
    Check (bit X) (fun i => Lives T (a i) (sample (b i))) := by
  have p := Computes.tab (r:=fun i => bit (sample (b (lo i)))) (ident (o:=bit X)).right
    (samplePC (v.ap ident.left.left) ident.right)
  exact (checkEvery (T:=fun i k => ¬ bit T (Cyl (sample (b i)) k) = 0)
    (Check.eq (Computes.ap u p) (kon 0)).neg d.succ).congr fun _ => (lives_iff _ _ _).symm

def Cheap (T : Real M) (j n : N M) := stretch (size (Lives T n) n) (S j) ≤ pow n

theorem cheapPC (u : TLe T X) (d : Computes (bit X) a) (v : Computes (bit X) b) :
    Check (bit X) (fun i => Cheap T (a i) (b i)) := by
  have h : Computes (bit X) (fun i => size (Lives T (b i)) (b i)) := by
    apply countLevelPC (T:=fun i => slice (Lives T (b i)) (b i)) _ v
      (fun _ _ ⟨r,e,_⟩ => ⟨r,e⟩)
    exact ((levelPC (v.ap ident.left) ident.right).both
      (livesPC u (v.ap ident.left) ident.right)).congr fun _ => (slice_iff (livesL _ _) _).symm
  exact Check.le (shiftPC h d.succ) (shiftPC (kon 1) v)

/-- A decidable predicate for every internal level and word. It needs no
choice of witnesses to termination. -/
def Kept (T : Real M) (j w : N M) := Cheap T j (lo w) ∧ Lives T (lo w) (sample w)

theorem make_test (u : TLe T X) :
    ∃ W : Real M, TLe W X ∧ ∀ j w, Mark W j w ↔ Kept T j w := by
  obtain ⟨W,c,h⟩ := check_real
    ((cheapPC u ident.left ident.right.left).both (livesPC u ident.right.left ident.right))
  exact ⟨W,c,fun j w => (h (cp j w)).trans (by rw [lo_cp,hi_cp]; rfl)⟩

/-- All registered cylinders at level j lie in the first affordable
finite stage, even when the model has nonstandard stages. -/
theorem budget (u : TLe T X) (h : ∀ j w, Mark W j w ↔ Kept T j w) : Budget W := by
  intro j n
  by_cases g : ∃ w, Hit W j n w
  · obtain ⟨_,r,_,w,l,p,_⟩ := g
    have d : LocalPred M (Cheap T j) := (cheapPC u (kon j) ident).localPred
    have k := min_spec (P:=Cheap T j) d ⟨lo w,((h _ _).mp p).1⟩
    let m := minim (Cheap T j)
    have le (t : N M) (q : Cheap T j t) : m ≤ t :=
      (total _ _).resolve_right (fun e => k.2 t e q)
    have mn : m ≤ n := ll (le _ ((h _ _).mp p).1) l
    have sub (s : Real M) (a : stage W j n s) : Lives T m s := by
      obtain ⟨v,_,q,e⟩ := a
      obtain ⟨c,f⟩ := (h _ _).mp q
      exact fun t => livesL T (lo v) _ _ ((sample_mem v).same e) f
        (stage_mono (le _ c) s t)
    change stretch (size (stage W j n) n) (S j) ≤ pow n
    apply ll (stretch_mono _ (size_mono (stageR _ _ _) (livesR T m) n sub))
    obtain ⟨t,rfl⟩ := apart mn
    rw [size_scale (livesR _ _) (livesL _ _)]
    exact scale_le k.1 t
  have e : charge W j n = 0 := (Card.zero (P:=Hit W j n) (fun a p => g ⟨a,p⟩)).value
  rw [e,zero_stretch]
  exact zle _

theorem partition (T : Real M) (n : N M) :
    plus (charge (Exit.treeOpen T) 0 n) (size (Lives T n) n) = pow n := by
  have a : slice (fun _ : Real M => True) n = Level n :=
    funext fun _ => propext ⟨fun ⟨v,e,_⟩ => ⟨v,e⟩,fun ⟨v,e⟩ => ⟨v,e,trivial⟩⟩
  have t : size (fun _ : Real M => True) n = pow n := by
    rw [size,a,(level_count n).value]
  rw [← t]
  symm
  exact size_add (stageR _ _ _) (livesR T n) (stageL _ _ _) (fun _ h q => q h)
    (fun _ => ⟨fun _ => Classical.em _,fun _ => trivial⟩)

theorem positive_of_random (u : TLe T X) (hr : ∀ n, bit T (Cyl r n) = 1)
    (rand : MartinLof X r) :
    ∃ d k, k < pow d ∧ Cap (Exit.treeOpen T) d k := by
  obtain ⟨W,c,h⟩ := make_test u
  obtain ⟨j,z⟩ := rand _ _ (emitAllPC c) (registers W) (budget u h)
  have failed (n) : ¬Cheap T j n := by
    intro b
    have t : Lives T n r := (lives_iff _ _ _).mpr (fun i _ g => nz ((hr i).symm.trans g))
    refine z ⟨Cyl r n,(h _ _).mpr ?_,own _ _⟩
    unfold Kept
    rw [Cyl,lo_tab]
    exact ⟨b,livesL _ _ _ _ (agreeCyl (sample_mem (Cyl r n))) t⟩
  obtain ⟨k,e⟩ := (casesN (pow (S j))).resolve_left (Ne.symm (ne_of_lt (pow_pos _)))
  refine ⟨S j,k,by rw [e]; exact next _,fun n => ?_⟩
  have v : pow n ≤ stretch (size (Lives T n) n) (S j) :=
    (total _ _).resolve_right (fun a => failed n (.inr a))
  have mass := congrArg (fun a => stretch a (S j)) (partition T n)
  rw [stretch_add,scaled_pow,e,show S k = plus k 1 by rw [show (1 : N M) = S 0 from rfl,ps,p0],
    stretch_add] at mass
  apply drop_add (a:=pow n)
  rw [comm,comm (pow n)]
  exact ll (monoR _ v) (.inl mass)


open RR.Internal (bounded_stage)
open RR.Internal.Joint (JointOpen universal)

variable {A : Real M → Prop} {s z w : Real M} {Γ : Type u} {B : Ctx M Γ}
variable {x y : Γ → Real M} {i : Γ → N M}

/-- Prefix closure and lexicographic order are interpreted over the
model's own natural numbers. -/
def Touch (A : Real M → Prop) (n : N M) (r : Real M) :=
  ∃ s, A s ∧ Agree r s n

def Closed (A : Real M → Prop) :=
  ∀ r, (∀ n, Touch A n r) → A r

def Prefer (A : Real M → Prop) (n : N M) (r : Real M) :=
  ∀ s, A s → ∀ i, i < n → Agree r s i → bit s i = 0 → bit r i = 0

def Least (A : Real M → Prop) (r : Real M) :=
  A r ∧ ∀ n, Prefer A n r

theorem touchD (d : Region M A) (u : Num B i) (v : RV B x) :
    D B (fun t => Touch A (i t) (x t)) := by
  apply D.exR
  let b := RV.view (V.last B)
  exact (d b).and (agreeD v.up b u.up)

theorem prefD (d : Region M A) (u : Num B i) (v : RV B x) :
    D B (fun t => Prefer A (i t) (x t)) := by
  apply allR
  let a := RV.view (V.last B)
  apply D.imp (d a)
  apply D.allN
  let k := Num.norm (V.last B.up)
  exact (k.lt u.up.up).imp ((agreeD v.up.up a.up k).imp
    (((bitD a.up k).eq (Num.const 0)).imp ((bitD v.up.up k).eq (Num.const 0))))

theorem prefL (A : Real M → Prop) (n : N M) : Local n (Prefer A n) := by
  intro a b h g s u i l e p
  rw [← h i l]
  exact g s u i l (fun j t => (h j (tll t (.inr l))).trans (e j t)) p

theorem finite_least (d : Region M A) (e : ∃ r, A r) (n : N M) :
    ∃ r, A r ∧ Prefer A n r := by
  apply D.ind (r:=fun n => ∃ r, A r ∧ Prefer A n r) _ _ _ n
  · apply D.exR
    let a := RV.view (V.last (base M))
    exact (d a).and (prefD d (Num.norm (V.root M)).up a)
  · obtain ⟨r,h⟩ := e
    exact ⟨r,h,fun _ _ i l => (lt0 i l).elim⟩
  rintro m ⟨r,h,v⟩
  by_cases p : ∃ s, A s ∧ Agree r s m ∧ bit s m = 0
  · obtain ⟨s,f,a,b⟩ := p
    refine ⟨s,f,fun w g i l t u => ?_⟩
    rcases ltS.mp l with rfl|l
    · exact b
    exact prefL _ _ r s a v w g i l t u
  refine ⟨r,h,fun w g i l t u => ?_⟩
  rcases ltS.mp l with rfl|l
  · exact (p ⟨w,g,t,u⟩).elim
  exact v w g i l t u

theorem least_exists (d : Region M A) (c : Closed A) (e : ∃ r, A r) : ∃ r, Least A r := by
  let P := fun n r => ¬ (Touch A n r ∧ Prefer A n r)
  have D : ChoiceDef M P := fun i r => ((touchD d i r).and (prefD d i r)).neg
  have L (n) : Local n (P n) := by
    rintro x y a h ⟨⟨s,g,b⟩,k⟩
    exact h ⟨⟨s,g,fun i l => (a i l).trans (b i l)⟩,prefL _ _ y x
      (fun i l => (a i l).symm) k⟩
  have U : ∀ m n, m ≤ n → ∀ x, P m x → P n x := by
    rintro m n l x h ⟨⟨s,g,b⟩,k⟩
    exact h ⟨⟨s,g,b.mono l⟩,fun y t i a => k y t i (tll a l)⟩
  apply Classical.byContradiction; intro h
  have H (x) : ∃ n, P n x := by
    apply Classical.byContradiction; intro q
    have v (n) : Touch A n x ∧ Prefer A n x := by
      apply Classical.byContradiction; intro b
      exact q ⟨n,b⟩
    exact h ⟨x,c _ (fun n => (v n).1),fun n => (v n).2⟩
  obtain ⟨n,b⟩ := bounded_stage D L U H
  obtain ⟨r,g,v⟩ := finite_least d e n
  exact b r ⟨⟨r,g,fun _ _ => rfl⟩,v⟩

theorem Least.unique (a : Least A r) (b : Least A s) : r = s := by
  have eq (n : N M) : Agree r s n := by
    apply D.ind (r:=Agree r s)
      (agreeD (RV.const _) (RV.const _) (Num.norm (V.root M))) _ _ n
    · exact fun i l => (lt0 _ l).elim
    intro m h i l
    rcases ltS.mp l with rfl|l
    · have p : bit s i = 0 ↔ bit r i = 0 :=
        ⟨a.2 _ s b.1 _ (next _) h,b.2 _ r a.1 _ (next _) (fun j t => (h j t).symm)⟩
      unfold bit at p ⊢
      by_cases u : M.mem i.v r.v <;> by_cases v : M.mem i.v s.v <;> simp [u,v,nz] at p ⊢
    exact h i l
  exact Real.by_bit fun i => eq _ _ (next _)

theorem eligible (X : Real M) : ∃ r, ¬JointOpen X 0 r := by
  obtain ⟨W,_,b,_,e,_⟩ := universal X
  apply Classical.byContradiction; intro h
  have all (r) : ∃ n, stage W 0 n r := (covered _ _ _).mp
    ((e _ _).mp (by apply Classical.byContradiction; intro t; exact h ⟨r,t⟩))
  obtain ⟨n,v⟩ := bounded_stage (P:=stage W 0)
    (fun i r => stageD (RV.const _) (Num.const _) i r)
    (stageL _ _) (fun _ _ l r => stage_mono l r) all
  have u : charge W 0 n = pow n := by
    have eq : Hit W 0 n = Level n := by
      funext w
      exact propext ⟨fun ⟨r,c,_⟩ => ⟨r,c⟩,fun ⟨r,c⟩ => ⟨r,c,v _⟩⟩
    change count (Hit W 0 n) = _
    rw [eq,(level_count n).value]
  have a := b 0 n
  rw [u,stretch_s,stretch_zero] at a
  have l : pow n ≤ 0 := drop_add (a:=pow n) (by rwa [p0])
  exact lt0 _ (tll (pow_pos _) l)


/-- Ternary relations in the model. The parameters of the graph are
fixed before the high oracle X is selected. -/
abbrev Graph (M : Model.{u}) := Real M → Real M → Real M → Prop

def InModel (G : Graph M) := ∀ {Γ : Type u} {B : Ctx M Γ} {x y z : Γ → Real M},
  RV B x → RV B y → RV B z → D B (fun t => G (x t) (y t) (z t))

def Near (G : Graph M) (n : N M) (X r z : Real M) :=
  ∃ a b c, G a b c ∧ Agree X a n ∧ Agree r b n ∧ Agree z c n

def Compact (G : Graph M) := ∀ X r z, (∀ n, Near G n X r z) → G X r z

def Active (G : Graph M) : Graph M :=
  fun X r z => G X r z ∧ ¬JointOpen X 0 r

def Winning (G : Graph M) : Graph M := fun X z r => Active G X r z

def Merged (G : Graph M) : Graph M := fun X _ z => ∃ r, Active G X r z

variable {G : Graph M} {y' : Γ → Real M}

theorem nearD (d : InModel G) (u : Num B i) (v : RV B x) (q : RV B y) (p : RV B y') :
    D B (fun t => Near G (i t) (x t) (y t) (y' t)) := by
  apply D.exR
  apply D.exR
  apply D.exR
  let a := (RV.view (V.last B)).up.up
  let b := (RV.view (V.last B.up)).up
  let c := RV.view (V.last B.up.up)
  exact (d a b c).and ((agreeD v.up.up.up a u.up.up.up).and
    ((agreeD q.up.up.up b u.up.up.up).and (agreeD p.up.up.up c u.up.up.up)))

theorem activeD (d : InModel G) : InModel (Active G) := by
  intro Γ B x y z u v w
  apply D.and (d u v w)
  apply D.neg
  apply D.exN
  apply D.exN
  let a := (Num.norm (V.last B)).up
  let b := Num.norm (V.last B.up)
  exact (a.lo.eq b.lo).and ((inCylD u.up.up a).and
    ((RR.Internal.Joint.acceptD (sampleD a) (Num.const 0) b).and (inCylD v.up.up b)))

theorem activeC (c : Compact G) : Compact (Active G) := by
  intro X r z h
  constructor
  · apply c
    intro n
    obtain ⟨a,b,t,⟨v,_⟩,q⟩ := h n
    exact ⟨a,b,t,v,q⟩
  rintro ⟨u,v,e,p,q,t⟩
  obtain ⟨a,b,s,⟨_,f⟩,l,k,_⟩ := h (lo u)
  rw [e] at k
  exact f ⟨u,v,e,p.transfer l,q,t.transfer k⟩

theorem mergedD (d : InModel G) : InModel (Merged G) := by
  intro Γ B x y z u _ w
  apply D.exR
  exact activeD d u.up (RV.view (V.last _)) w.up

theorem winningD (d : InModel G) : InModel (Winning G) :=
  fun u v w => activeD d u w v

theorem winningC (c : Compact G) : Compact (Winning G) := by
  intro X z r h
  apply activeC c X r z
  intro n
  obtain ⟨a,b,t,p,l,k,q⟩ := h n
  exact ⟨a,t,b,p,l,q,k⟩

/-- Compact projection, with no external selection of a sequence of
witnesses. -/
theorem mergedC (d : InModel G) (c : Compact G) : Compact (Merged G) := by
  intro X _ z h
  let P := fun n r => ¬ Near (Active G) n X r z
  have D : ChoiceDef M P := fun i a =>
    (nearD (activeD d) i (RV.const _) a (RV.const _)).neg
  have L (n) : Local n (P n) := by
    rintro x y l p ⟨a,b,t,v,g,f,k⟩
    exact p ⟨a,b,t,v,g,fun i u => (l i u).trans (f i u),k⟩
  have U : ∀ m n, m ≤ n → ∀ x, P m x → P n x := by
    rintro m n l r q ⟨a,b,t,v,g,f,k⟩
    exact q ⟨a,b,t,v,g.mono l,f.mono l,k.mono l⟩
  apply Classical.byContradiction; intro q
  have H (r) : ∃ n, P n r := by
    apply Classical.byContradiction; intro t
    exact q ⟨r,activeC c X r z (fun n => Classical.byContradiction (fun b => t ⟨n,b⟩))⟩
  obtain ⟨n,v⟩ := bounded_stage D L U H
  obtain ⟨a,_,b,⟨r,t⟩,g,_,k⟩ := h n
  exact v r ⟨a,r,b,t,g,fun _ _ => rfl,k⟩

theorem fiberC (c : Compact G) (X Y : Real M) : Closed (G X Y) := by
  intro z h
  apply c
  intro n
  obtain ⟨a,p,e⟩ := h n
  exact ⟨X,Y,a,p,fun _ _ => rfl,fun _ _ => rfl,e⟩

/-- A global table of incidences, including at nonstandard lengths. -/
def TableCode (G : Graph M) (K : Real M) :=
  ∀ i w, Mark K i w ↔
    ∃ a b c, G a b c ∧ InCyl a (lo i) ∧ InCyl b (hi i) ∧ InCyl c w

theorem make_code (d : InModel G) : ∃ K, TableCode G K := by
  apply mark_set
  apply D.exR
  apply D.exR
  apply D.exR
  let a := (RV.view (V.last (base M))).up.up
  let b := (RV.view (V.last (base M).up)).up
  let c := RV.view (V.last (base M).up.up)
  let w := (Num.norm (V.root M)).up.up.up
  exact (d a b c).and ((inCylD a w.lo.lo).and ((inCylD b w.lo.hi).and (inCylD c w.hi)))

def TreeOf (A : Real M → Prop) (T : Real M) :=
  ∀ r, A r ↔ ∀ n, bit T (Cyl r n) = 1

theorem section_tree {K X Y O : Real M} (d : TableCode G K) (c : Compact G)
    (k : TLe K O) (u : TLe X O) (v : TLe Y O) :
    ∃ T, TLe T O ∧ TreeOf (G X Y) T := by
  have f : Computes (bit O) (fun i => Cyl X (lo i)) :=
    Computes.tab (r:=fun _ => bit X) ident.left (Computes.ap u ident.right)
  have g : Computes (bit O) (fun i => Cyl Y (lo i)) :=
    Computes.tab (r:=fun _ => bit Y) ident.left (Computes.ap v ident.right)
  obtain ⟨T,h,p⟩ := check_real (Check.eq (Computes.ap k ((f.pair g).pair ident)) (kon 1))
  refine ⟨T,h,fun r => ?_⟩
  have key (n) : bit T (Cyl r n) = 1 ↔
      ∃ a b t, G a b t ∧ InCyl a (Cyl X n) ∧ InCyl b (Cyl Y n) ∧ InCyl t (Cyl r n) := by
    rw [bit_one,p,bit_one]
    change Mark K (cp (Cyl X (lo (Cyl r n))) (Cyl Y (lo (Cyl r n)))) (Cyl r n) ↔ _
    rw [d,lo_cp,hi_cp,show lo (Cyl r n) = n from lo_tab _ _]
  constructor
  · exact fun m n => (key _).mpr ⟨X,Y,r,m,own _ _,own _ _,own _ _⟩
  intro m
  apply c
  intro n
  obtain ⟨a,b,t,e,i,j,q⟩ := (key n).mp (m n)
  exact ⟨a,b,t,e,agreeCyl i,agreeCyl j,agreeCyl q⟩


/-- The direction of the randomness theorem needed at the single pair.
It concerns all internal random reals, independently of G. -/
def SwapRandomness (M : Model.{u}) := ∀ x r z : Real M,
  MartinLof x r → MartinLof (join x r) z → MartinLof x z ∧ MartinLof (join x z) r

theorem swap_of_one
    (h : ∀ a b c : Real M, MartinLof a b → MartinLof (join a b) c →
      MartinLof (join a c) b) : SwapRandomness M :=
  fun a b c r m =>
    ⟨fun p U v => m p U (Computes.trans (join_l a b) v),h a b c r m⟩

/-- First choose the two tables, then an arbitrary X in their cone.
The strict cap on the *complement* of the winning tree is the model's
positive measure certificate, with its own denominator and numerator. -/
theorem select (d : InModel G) (c : Compact G) (swap : SwapRandomness M) :
    ∃ B : Real M, ∀ X, TLe B X →
      (∀ r, ∃ z, Least (G X r) z ∧ MartinLof (join X r) z) →
      ∃ z L W, Least (Merged G X X) z ∧ TLe L X ∧ TreeOf (Merged G X X) L ∧
        MartinLof X z ∧ TLe W (join X z) ∧ TreeOf (Winning G X z) W ∧
        (∃ a k, k < pow a ∧ Cap (Exit.treeOpen W) a k) ∧
        ∀ r, Winning G X z r → Least (G X r) z := by
  obtain ⟨K,l⟩ := make_code (mergedD d)
  obtain ⟨Q,q⟩ := make_code (winningD d)
  refine ⟨join K Q,fun X h sections => ?_⟩
  obtain ⟨L,v,e⟩ := section_tree l (mergedC d c) ((join_l _ _).trans h) (TLe.refl X) (TLe.refl X)
  obtain ⟨a,g⟩ := eligible X
  obtain ⟨b,y,_⟩ := sections a
  have R : Region M (Merged G X X) := fun z => mergedD d (RV.const _) (RV.const _) z
  obtain ⟨z,p⟩ := least_exists R (fiberC (mergedC d c) X X) ⟨b,a,y.1,g⟩
  have m (r) (t : Winning G X z r) : Least (G X r) z :=
    ⟨t.1,fun n w u => p.2 n w ⟨r,u,t.2⟩⟩
  obtain ⟨r,t⟩ := p.1
  obtain ⟨w,s,f⟩ := sections r
  rw [s.unique (m _ t)] at f
  obtain ⟨_,_,_,_,_,_,avoid⟩ := universal X
  obtain ⟨u,b⟩ := swap _ _ _ (avoid _ _ t.2) f
  obtain ⟨W,a,j⟩ := section_tree q (winningC c) (((join_r _ _).trans h).trans (join_l X z))
    (join_l X z) (join_r X z)
  exact ⟨z,L,W,p,v,e,u,a,j,positive_of_random a ((j r).mp t) b,m⟩


open RR.Internal (Positive)
open RR.Internal.Reading (Cut from_closed closed_gap)

/-- A strict bound on the open complement gives a positive class in the
same outer-measure convention as A.4.3. -/
theorem positive {d k : N M} (t : TreeOf A T) (h : k < pow d)
    (v : Cap (Exit.treeOpen T) d k) : Positive A := by
  refine ⟨S d,?_⟩
  rintro ⟨B,q,g⟩
  let U := Exit.treeOpen T
  let F := fun n r => stage U 0 n r ∨ stage B (S d) n r
  have D : ChoiceDef M F := fun i a => (stageD (RV.const _) (Num.const _) i a).or
    (stageD (RV.const _) (Num.const _) i a)
  have L (n) : Local n (F n) := fun x y l e =>
    e.imp (stageL _ _ _ x y l) (stageL _ _ _ x y l)
  have R : ∀ m n, m ≤ n → ∀ r, F m r → F n r := fun _ _ l r e =>
    e.imp (stage_mono l r) (stage_mono l r)
  have covered' (x) : ∃ n, F n x := by
    by_cases a : OpenAt U 0 x
    · obtain ⟨n,c⟩ := (covered _ _ _).mp a
      exact ⟨n,.inl c⟩
    have b : A x := by
      apply (t x).mpr
      intro n
      have u : bit T (Cyl x n) ≠ 0 := fun e => a ((Exit.outside _ _).mpr ⟨n,e⟩)
      unfold bit at *
      split
      · rfl
      exact (u (ite_eq_right ‹_›)).elim
    obtain ⟨n,c⟩ := (covered _ _ _).mp (g x b)
    exact ⟨n,.inr c⟩
  obtain ⟨n,u⟩ := bounded_stage D L R covered'
  have f : size (Lives T n) n ≤ charge B (S d) n :=
    size_mono (livesR _ _) (stageR _ _ _) n (fun r a => (u r).resolve_left a)
  have y : pow n ≤ stretch (size (Lives T n) n) d := by
    apply drop_add (a:=stretch (charge U 0 n) d)
    rw [← stretch_add,show plus (charge U 0 n) (size (Lives T n) n) = pow n from partition T n]
    exact Exit.uniform_of_gap h v n
  have w := ll (stretch_mono (S d) f) ((bound_iff _ _).mp q n)
  rw [stretch_s] at w
  have l : pow n ≤ 0 := drop_add (a:=pow n) (by rw [p0]; exact ll (sum_mono y y) w)
  exact lt0 _ (tll (pow_pos _) l)

def PredicateInModel (P : Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {B : Ctx M Γ} {r s : Γ → Real M},
    RV B r → RV B s → D B (fun t => P (r t) (s t))

def Realizes (f : Real M) (P : Real M → Real M → Prop) (i : N M) (r : Real M) :=
  ∃ u, Finite.Implements (join f r) i (bit u) ∧ P r u

variable {P : Real M → Real M → Prop} {f E : Real M}

theorem realizesD (p : PredicateInModel P) (f : Real M) :
    ChoiceDef M (Realizes f P) := by
  intro Γ B i r u v
  apply D.exR
  let w := RV.view (V.last B)
  exact (Program.implementsD ((RV.const f).join v.up) u.up w).and (p v.up w)

/-- Choose a closed core on which the same actual program works.
At every stage the relative surviving mass in the selected cylinder
exceeds 1 - 2^(-b). In particular b = 7 gives a limiting lower bound
of 127/128, strictly above 99/100. -/
theorem choose_program (ad : AD M) (d : Region M A) (a : Positive A)
    (p : PredicateInModel P) (e : Small E)
    (ae : ∀ r, ¬AllOpen E r → ∃ u, TLe u (join f r) ∧ P r u) (b : N M) :
    ∃ i U x m, ¬Cut true U b x m ∧ ∀ r, ¬OpenAt U 0 r → A r ∧ Realizes f P i r := by
  obtain ⟨k,v⟩ := a
  let F := fun i r => A r ∧ Realizes f P i r
  have j : ChoiceDef M F := fun i r => (d r).and (realizesD p f i r)
  have pos : ∃ i, ¬Thin (F i) (plus (S k) (S i)) := by
    apply Classical.byContradiction; intro t
    have s := thin_sum (k:=S k) ad j (fun i => not_not.mp fun u => t ⟨i,u⟩)
    have n : Thin (AllOpen E) (S k) := ⟨E,e _,fun _ h => h _⟩
    apply v
    apply (n.either s).sub
    intro r ar
    by_cases g : AllOpen E r
    · exact .inl g
    obtain ⟨u,h,l⟩ := ae r g
    obtain ⟨i,h⟩ := Finite.compile h
    exact .inr ⟨i,ar,u,h,l⟩
  obtain ⟨i,o⟩ := pos
  apply Classical.byContradiction; intro t
  apply o
  apply from_closed ad (fun r => j (Num.const _) r)
  intro U sub
  exact closed_gap (b:=b)
    (fun x m => not_not.mp fun z => t ⟨i,U,x,m,z,sub⟩) _


/-- Ordinary invariance is used only through equality of two input
degrees. No common representative for all R is required. -/
theorem select_and_read (ad : AD M) (d : InModel G) (c : Compact G)
    (swap : SwapRandomness M) :
    ∃ B : Real M, ∀ X, TLe B X →
      (∀ r, ∃ z, Least (G X r) z ∧ MartinLof (join X r) z) →
      ∃ z L, Least (Merged G X X) z ∧ TLe L X ∧ TreeOf (Merged G X X) L ∧
        MartinLof X z ∧ ∀ (F : Real M → M.obj) (y : Real M → Real M) (f E : Real M)
          (P : Real M → Real M → Prop) (b : N M),
        RR.Internal.DegreeMap F →
        (∀ r, degree (y r) = degree (join X r)) →
        Small E → (∀ r, ¬AllOpen E r → F (join X r) = degree (join f r)) →
        PredicateInModel P → (∀ r, ∃ u, F (y r) = degree u ∧ P r u) →
        ∃ i U x m, ¬Cut true U b x m ∧ ∀ r, ¬OpenAt U 0 r →
          Winning G X z r ∧ Least (G X r) z ∧ Realizes f P i r := by
  obtain ⟨B,h⟩ := select d c swap
  refine ⟨B,fun X v t => ?_⟩
  obtain ⟨z,L,W,l,u,j,g,_,w,⟨a,k,r,q⟩,least⟩ := h X v t
  refine ⟨z,L,l,u,j,g,fun F y f E P b H eq e add p choice => ?_⟩
  have D : Region M (Winning G X z) := fun x => winningD d (RV.const _) (RV.const _) x
  have ae : ∀ r, ¬AllOpen E r → ∃ u, TLe u (join f r) ∧ P r u := by
    intro r hr
    obtain ⟨s,t,m⟩ := choice r
    rw [H.2.2 _ _ (eq r),add r hr] at t
    exact ⟨s,((degree_eq _ _).mp t).2,m⟩
  obtain ⟨i,U,x,m,g,v⟩ := choose_program ad D (positive w r q) p e ae b
  exact ⟨i,U,x,m,g,fun r t => ⟨(v r t).1,least r (v r t).1,(v r t).2⟩⟩


/-- The graphs of the selected family (after substituting the coding
map) and of the scalar relation may both have non-singleton fibers.
Project out the witness m without making any choice at ties. -/
def Pulled (K F : Graph M) : Graph M := fun X r w => ∃ m, K X r m ∧ F r w m

variable {K F : Graph M}

theorem pulledD (dk : InModel K) (df : InModel F) : InModel (Pulled K F) := by
  intro Γ B x r w a b d
  apply D.exR
  let m := RV.view (V.last B)
  exact (dk a.up b.up m).and (df b.up d.up m)

theorem near_local (G : Graph M) (X r : Real M) (n : N M) :
    Local n (Near G n X r) := by
  rintro z w e ⟨a,b,t,v,g,f,k⟩
  exact ⟨a,b,t,v,g,f,fun i l => (e i l).symm.trans (k i l)⟩

theorem Near.down {X r w : Real M} (l : m ≤ n) (h : Near G n X r w) : Near G m X r w := by
  obtain ⟨a,b,t,v,g,f,k⟩ := h
  exact ⟨a,b,t,v,g.mono l,f.mono l,k.mono l⟩

theorem pulledC (dk : InModel K) (df : InModel F) (ck : Compact K)
    (cf : Compact F) : Compact (Pulled K F) := by
  intro X r w h
  let P := fun n z => ¬(Near K n X r z ∧ Near F n r w z)
  have d : ChoiceDef M P := fun n z =>
    ((nearD dk n (RV.const _) (RV.const _) z).and
      (nearD df n (RV.const _) (RV.const _) z)).neg
  have l (n) : Local n (P n) := by
    intro u v e a b
    have t : Agree v u n := fun i j => (e i j).symm
    exact a ⟨near_local _ _ _ _ _ _ t b.1,near_local _ _ _ _ _ _ t b.2⟩
  have u : ∀ m n, m ≤ n → ∀ z, P m z → P n z := fun _ _ k _ a b =>
    a ⟨b.1.down k,b.2.down k⟩
  apply Classical.byContradiction; intro q
  have all (z) : ∃ n, P n z := by
    apply Classical.byContradiction; intro t
    have v (n) : Near K n X r z ∧ Near F n r w z :=
      Classical.byContradiction (fun b => t ⟨n,b⟩)
    exact q ⟨z,ck _ _ _ (fun n => (v n).1),cf _ _ _ (fun n => (v n).2)⟩
  obtain ⟨n,v⟩ := bounded_stage d l u all
  obtain ⟨a,b,c,⟨z,k,f⟩,j,g,i⟩ := h n
  exact v z ⟨⟨a,b,z,k,j,g,fun _ _ => rfl⟩,⟨b,c,z,f,g,i,fun _ _ => rfl⟩⟩

/-- The first differing bit belongs to the model. -/
def Earlier (s r : Real M) := ∃ i, Agree s r i ∧ bit s i = 0 ∧ bit r i = 1

theorem Least.not_earlier (a : Least A r) (u : A s) : ¬Earlier s r := by
  rintro ⟨i,l,b,c⟩
  exact nz (c.symm.trans (a.2 _ s u _ (next i) (fun j h => (l j h).symm) b))

theorem least_of_no_earlier (a : A r) (h : ∀ s, A s → ¬Earlier s r) : Least A r := by
  refine ⟨a,fun _ s u i _ l b => ?_⟩
  have v : bit r i ≠ 1 := fun e => h s u ⟨i,fun j t => (l j t).symm,b,e⟩
  unfold bit at v ⊢
  split
  · exact (v (ite_eq_left ‹_›)).elim
  rfl

/-- Strict comparison against a random *reference* suffices. The other
inputs, and their images, need not be random or have unique expansions. -/
theorem pulled_minimum {Y : Real M}
    (order : ∀ a b c e, MartinLof (join X r) b → Earlier a b → F r a c → F r b e → Earlier c e)
    (a : Least (K X r) Y)
    (pre : ∃ w, MartinLof (join X r) w ∧ F r w Y) :
    ∃ w, Least (Pulled K F X r) w ∧ MartinLof (join X r) w ∧ F r w Y := by
  obtain ⟨w,z,t⟩ := pre
  refine ⟨w,least_of_no_earlier ⟨Y,a.1,t⟩ ?_,z,t⟩
  rintro s ⟨u,g,e⟩ h
  exact a.not_earlier g (order _ _ _ _ z h e t)

/-- Substituting the continuous coding map into the supplied closed
family. Continuity and all lengths refer to the model. -/
def ContinuousCode (v : Real M → Real M → Real M) :=
  ∀ X r n, ∃ m, ∀ x y, Agree X x m → Agree r y m → Agree (v X r) (v x y) n

def CodeInModel (v : Real M → Real M → Real M) :=
  ∀ {Γ : Type u} {B : Ctx M Γ} {x y : Γ → Real M}, RV B x → RV B y →
    RV B (fun t => v (x t) (y t))

variable {v : Real M → Real M → Real M} {L : Real M → Real M → Prop}

theorem codedD (d : PredicateInModel L) (k : CodeInModel v) :
    InModel (fun X r z => L (v X r) z) :=
  fun a b t => d (k a b) t

theorem codedC (c : Compact (fun X _ z => L X z)) (k : ContinuousCode v) :
    Compact (fun X r z => L (v X r) z) := by
  intro X r z h
  apply c (v X r) r z
  intro n
  obtain ⟨m,t⟩ := k X r n
  obtain ⟨a,b,w,l,q,e,f⟩ := h (plus m n)
  exact ⟨v a b,r,w,l,t _ _ (q.mono (leP _ _)) (e.mono (leP _ _)),
    fun _ _ => rfl,f.mono (leQ _ _)⟩

end FirstJump.AttainmentInternal
