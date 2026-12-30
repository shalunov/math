import FirstJump.Minima.Internal.Split
import RR.ModelJointLaw
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
open Classical Computes RR.Internal
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {o a b c d f : Fn M}
variable {x y z r m U V W : Real M} {i j k n t s w : N M}

open RR.Internal.Joint

def interleave (R : Real M → Real M → Prop) (x : Real M) :=
  R (evenPart x) (oddPart x)

/-- A clopen rectangle union at a common depth in the two coordinates. -/
structure GridAt (n : N M) (R : Real M → Real M → Prop) : Prop where
  localAt : ∀ x y z r, Agree x y n → Agree z r n → R x z → R y r
  defined : ∀ {Γ : Type u} {A : Ctx M Γ} {X Y : Γ → Real M},
    RV A X → RV A Y → D A (fun i => R (X i) (Y i))

variable {R : Real M → Real M → Prop} {B : Real M → Prop} {l : N M}

theorem GridAt.row (g : GridAt n R) (x : Real M) : Region M (R x) :=
  fun t => g.defined (RV.const _) t

theorem GridAt.rowL (g : GridAt n R) (x : Real M) : Local n (R x) :=
  fun _ _ v => g.localAt _ _ _ _ (fun _ _ => rfl) v

theorem GridAt.unary (g : GridAt n R) : Region M (interleave R) :=
  fun t => g.defined (evenD t) (oddD t)

theorem GridAt.unaryL (g : GridAt n R) : Local (ev n) (interleave R) :=
  fun _ _ h => g.localAt _ _ _ _ (split_agree h).1 (split_agree h).2

theorem GridAt.sections (g : GridAt n R) (h : Inside f) :
    SeqDef M (fun i => slice (R (sample (f i))) n) := by
  intro Γ A i w a b
  apply D.exR
  let y := RV.view (IU823FO.V.last A)
  exact (b.up.eq (cylD y (Num.const _))).and
    (g.defined (sampleD ((FnV.fixed h).call a.up)) y)

theorem GridAt.section_size (g : GridAt n R) {X : Γ → Real M} (u : RV A X) :
    Num A (fun i => size (R (X i)) n) := by
  apply countD (P:=fun i => slice (R (X i)) n)
  apply D.exR
  let x := RV.view (IU823FO.V.last A.up)
  exact ((Num.norm (IU823FO.V.last A)).up.eq (cylD x (Num.const _))).and
    (g.defined u.up.up x)

theorem GridAt.same (g : GridAt n R) (v : Agree x y n) : R x = R y :=
  funext fun _ => propext ⟨g.localAt _ _ _ _ v (fun _ _ => rfl),
    g.localAt _ _ _ _ (fun i l => (v i l).symm) (fun _ _ => rfl)⟩

def heavy (n b : N M) (R : Real M → Real M → Prop) (x : Real M) :=
  pow n < stretch (size (R x) n) b

theorem GridAt.heavyR (g : GridAt n R) (b : N M) : Region M (heavy n b R) :=
  fun t => (Num.const _).lt (stretchD (g.section_size t) (Num.const _))

theorem GridAt.heavyL (g : GridAt n R) (b : N M) : Local n (heavy n b R) := by
  intro x y v
  unfold heavy
  rw [g.same v]
  exact id

theorem canonical_agree {u v : N M} (p : Level n u) (q : Level n v)
    (h : Agree (sample u) (sample v) n) : u = v :=
  ((level_iff _ _).mp p).trans ((cyl_eq h).trans ((level_iff _ _).mp q).symm)

def pairWord (f : Fn M) (n i : N M) :=
  Cyl (join (sample (f (lo i))) (sample (hi i))) (ev n)

theorem pairWord_in (v : Inside f) (n : N M) : Inside (pairWord f n) := by
  let i := Num.norm (IU823FO.V.root M)
  exact graph_exists (cylD ((sampleD ((FnV.fixed v).call i.lo)).join
    (sampleD i.hi)) (Num.const _))

/-- The finite Fubini identity on an arbitrary horizontal clopen.
Lists is an internal enumeration, so this includes nonstandard depths. -/
theorem GridAt.restrict (g : GridAt n R) (v : Inside f)
    (u : Lists (slice B n) l f) (q : Local n B) :
    size (fun x => B (evenPart x) ∧ interleave R x) (ev n) =
      count (Pairs (fun i => slice (R (sample (f i))) n) l) := by
  let Q := fun i => slice (R (sample (f i))) n
  have bound (i w) (p : Q i w) : Level n w := ⟨p.choose,p.choose_spec.1⟩
  have d : SeqDef M Q := g.sections v
  have vd : SeqDef M (Pairs Q) := pairsD d
  have card := counted (vd.row l) (pairs_bound bound l)
  have levels (i) (h : i < l) : Level n (f i) := ((slice_iff q _).mp (u.has h)).1
  apply Card.value
  apply card.map (pairWord_in v n)
  · rintro _ _ ⟨i,w,rfl,a,p⟩ ⟨j,b,rfl,c,d⟩ e
    simp only [pairWord,lo_cp,hi_cp] at e
    have h := split_inter (n:=n) (x:=sample (f i)) (z:=sample w) (y:=sample (f j))
      (r:=sample b) (agreeCyl (by rw [e];exact own _ _))
    rw [u.1 _ _ a c (canonical_agree (levels _ a) (levels _ c) h.1),
      canonical_agree (bound _ _ p) (bound _ _ d) h.2]
  intro a
  constructor
  · rintro ⟨r,rfl,t,p⟩
    obtain ⟨i,h,e⟩ := (u.2 _).mp ⟨evenPart r,rfl,t⟩
    have z : Agree (evenPart r) (sample (f i)) n := by
      rw [e]
      exact agreeCyl (sample_mem _)
    have w := agreeCyl (sample_mem (Cyl (oddPart r) n))
    refine ⟨cp i (Cyl (oddPart r) n),⟨i,_,rfl,h,oddPart r,rfl,?_⟩,?_⟩
    · rw [← g.same z]
      exact p
    simp only [pairWord,lo_cp,hi_cp]
    exact (cyl_eq (inter_agree z w)).symm.trans (by rw [join_parts])
  rintro ⟨_,⟨i,w,rfl,h,p⟩,rfl⟩
  simp only [pairWord,lo_cp,hi_cp]
  refine ⟨_,rfl,?_⟩
  simp only [interleave,even_join,odd_join]
  exact ⟨((slice_iff q _).mp (u.has h)).2,((slice_iff (g.rowL _) _).mp p).2⟩

theorem GridAt.paid (g : GridAt n R)
    (h : ∀ x, stretch (size (R x) n) k ≤ pow n) :
    stretch (size (interleave R) (ev n)) k ≤ pow (ev n) := by
  let B := fun _ : Real M => True
  have v : Local n B := fun _ _ _ => id
  have s : slice B n = Level n := by
    funext w
    exact propext ⟨fun ⟨r,e,_⟩ => ⟨r,e⟩,fun ⟨r,e⟩ => ⟨r,e,trivial⟩⟩
  obtain ⟨p,t⟩ := (show Card (slice B n) (pow n) by rw [s]; exact level_count n)
  have e := g.restrict (fnVal M p) t v
  simp only [B,true_and] at e
  rw [e]
  let Q := fun i => slice (R (sample (val M p i))) n
  have hq : SeqDef M Q := g.sections (fnVal M p)
  have f := pairs_paid (Q:=Q) hq (n:=n)
    (fun _ _ ⟨r,e,_⟩ => ⟨r,e⟩) (pow n) k (fun _ _ => h _)
  rw [ev,show pow (plus n n) = stretch (pow n) n from stretch_assoc 1 n n]
  exact f

/-- Dual to the provider's upper bound for variable rows. -/
theorem pairs_lower {Q : N M → N M → Prop} (v : SeqDef M Q)
    (d : ∀ i w, Q i w → Level n w) (l b : N M)
    (p : ∀ i, i < l → pow n ≤ stretch (count (Q i)) b) :
    stretch l n ≤ stretch (count (Pairs Q l)) b := by
  have a : SeqDef M (Pairs Q) := pairsD v
  have t (i) := counted (a.row i) (pairs_bound d i)
  apply D.ind (r:=fun i => i ≤ l → stretch i n ≤ stretch (count (Pairs Q i)) b) _ _ _ l (refl _)
  · let i := Num.norm (IU823FO.V.root M)
    exact (i.le (Num.const _)).imp ((stretchD i (Num.const _)).le
      (stretchD (a.size i) (Num.const _)))
  · intro _
    rw [zero_stretch]
    exact zle _
  intro i ih u
  let T := fun z => ∃ w, Q i w ∧ cp i w = z
  have c : Card T (count (Q i)) :=
    (finite_level (v.row i) (d i)).map (f:=cp i) (graph_exists (by fd))
      (fun _ _ _ _ h => (cp_inj h).2) (fun _ => Iff.rfl)
  have y : count (Pairs Q (S i)) = plus (count (Pairs Q i)) (count (Q i)) := by
    apply Card.value
    apply (t i).add c
    · rintro _ ⟨j,w,rfl,e,_⟩ ⟨_,_,h⟩
      exact ne_of_lt e (cp_inj h).1.symm
    intro z
    constructor
    · rintro ⟨j,w,rfl,e,r⟩
      rcases ltS.mp e with rfl|q
      · exact .inr ⟨_,r,rfl⟩
      exact .inl ⟨_,_,rfl,q,r⟩
    rintro (⟨j,w,rfl,e,t⟩|⟨w,t,rfl⟩)
    · exact ⟨_,_,rfl,trans e (next _),t⟩
    exact ⟨_,_,rfl,next _,t⟩
  rw [y,stretch_add,show S i = plus i 1 by rw [show (1:N M) = S 0 from rfl,ps,p0],stretch_add]
  exact sum_mono (ih (ll (.inr (next _)) u)) (p _ (Sle.mp u))

theorem GridAt.markov (g : GridAt n R)
    (h : stretch (size (interleave R) (ev n)) (plus k w) ≤ pow (ev n)) :
    stretch (size (heavy n w R) n) k ≤ pow n := by
  let H := heavy n w R
  obtain ⟨p,v⟩ := size_card (g.heavyR w) n
  have l := g.heavyL w
  let Q := fun i => slice (R (sample (val M p i))) n
  have hq : SeqDef M Q := g.sections (fnVal M p)
  have s := pairs_lower (Q:=Q) hq (n:=n)
    (fun _ _ ⟨r,e,_⟩ => ⟨r,e⟩) (size H n) w
    (fun i a => le_of_lt (((slice_iff l _).mp (v.has a)).2))
  rw [← g.restrict (fnVal M p) v l] at s
  have u := size_mono (P:=fun x => H (evenPart x) ∧ interleave R x)
    (fun x => (g.heavyR w (evenD x)).and (g.unary x)) g.unary (ev n) (fun _ t => t.2)
  have t := stretch_mono k (ll s (stretch_mono w u))
  rw [stretch_swap _ n k,← stretch_assoc _ w k,comm w k] at t
  apply cancel_stretch (n:=n)
  rw [pow,← stretch_assoc 1 n n]
  exact ll t h

end FirstJump.Minima.Internal
