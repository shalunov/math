import RR.ModelTickets

/-! A single internal field of all test codes, and its exact finite fair laws.
Each mass is an internal cardinal with denominator 2^n, so the charge
calculation uses neither external reals nor an assumption of standard omega. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Joint
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i j k : Γ → N M}
variable {X O r : Real M} {p q a b c : Fn M} {n m w : N M}

theorem acceptD (u : RV A x) (v : Num A i) (l : Num A j) :
    D A (fun z => Accept (x z) (i z) (j z)) := by
  have d := accept_check (O:=view M M.empty) ident.left ident.right.left ident.right.right
  have e : D A (fun z => Accept (sample (Cyl (x z) (lo (j z)))) (i z) (j z)) := by
    simpa only [lo_cp,hi_cp] using d.localPred ((cylD u l.lo).cp (v.cp l))
  exact e.congr fun _ => (accept_local (agreeCyl (sample_mem _)) _).symm

def test (X : Real M) :=
  tape (fun h => if Accept X (lo h) (hi h) then 1 else 0)

theorem testD (u : RV A x) : RV A (fun z => test (x z)) := by
  apply FnV.tape
  let h := Num.norm (V.last A)
  exact Num.cond (acceptD u.up h.lo h.hi) (Num.const _) (Num.const _)

theorem test_field (M : Model.{u}) : Field (M:=M) (fun X => (test X).v) := by
  obtain ⟨G,w⟩ := replace (M.power M.omega) ((V.root M).ord (testD (RV.view (V.root M))).v)
  refine ⟨G,fun z => (w _).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,m,rfl⟩
    let r : Real M := ⟨a,(M.power_spec _ _).mp m⟩
    exact ⟨r,by change M.ordered r.v (test (view M r.v)).v = _; rw [view_eq]⟩
  rintro ⟨X,rfl⟩
  exact ⟨X.v,(M.power_spec _ _).mpr X.sub,by rw [view_eq]⟩

theorem test_bit (X : Real M) (w : N M) :
    bit (test X) w = 1 ↔ Accept X (lo w) (hi w) := by
  let h := Num.norm (V.root M)
  have d : Inside (fun t => if Accept X (lo t) (hi t) then (1 : N M) else 0) :=
    graph_exists (Num.cond (acceptD (RV.const X) h.lo h.hi) (Num.const _) (Num.const _))
  rw [test,d.bit_tape]
  by_cases e : Accept X (lo w) (hi w) <;> simp [e,Ne.symm nz]

theorem mark (X : Real M) (j w : N M) : Mark (test X) j w ↔ Accept X j w := by
  rw [Mark,← bit_one,test_bit,lo_cp,hi_cp]

theorem test_computable (X : Real M) : TLe (test X) X := by
  have u := Computes.tab (r:=fun _ => bit X) (o:=bit X) ident.right.left
    ((Computes.self (bitIn X)).ap ident.right)
  apply read_tape
  apply (accept_check u ident.left ident.right).congr
  intro z
  exact (accept_local (agreeCyl (sample_mem _)) _).symm.trans (test_bit _ _).symm

theorem test_exact (X r : Real M) :
    MartinLof X r ↔ ¬AllOpen (test X) r := by
  obtain ⟨_,_,_,_,_,g,_⟩ := universal X
  rw [g]
  exact not_congr (forall_congr' fun j => exact_open (mark X) j r)

/-- At a bounded horizon we need just the actual prefixes of the candidate. -/
theorem replay (X r : Real M) (j n : N M) :
    stage (test X) j n r ↔ ∃ k, k < S n ∧ Accept X j (Cyl r k) := by
  constructor
  · rintro ⟨w,l,h,v⟩
    obtain ⟨e,b,f,a,g⟩ := (mark X j w).mp h
    refine ⟨lo w,ltS.mpr l,e,?_,?_,?_,?_⟩
    · rwa [Cyl,lo_tab]
    · rwa [Cyl,lo_tab]
    · rwa [Cyl,lo_tab]
    rw [Cyl,lo_tab]
    have q := agreeCyl (sample_mem (Cyl r (lo w)))
    exact Oracle.seenL _ _ _ _ _ _ (fun i t => ((sample_mem w).same v i t).trans (q i t)) g
  rintro ⟨k,l,h⟩
  exact ⟨Cyl r k,by rw [Cyl,lo_tab]; exact ltS.mp l,(mark X _ _).mpr h,own _ _⟩

theorem prefix_check (u : Computes (bit O) p) (v : Computes (bit O) a) :
    Computes (bit O) (fun i => Cyl (sample (p i)) (a i)) :=
  Computes.tab (r:=fun i => bit (sample (p i))) v (samplePC (u.ap ident.left) ident.right)

theorem stage_check (u : Computes (bit O) p) (v : Computes (bit O) a)
    (l : Computes (bit O) b) (t : Computes (bit O) c) :
    Check (bit O) (fun i => stage (test (sample (p i))) (a i) (b i) (sample (c i))) := by
  apply Check.congr _ fun _ => (replay _ _ _ _).symm
  apply checkSome _ l.succ
  exact accept_check (u.ap ident.left) (v.ap ident.left)
    (prefix_check (t.ap ident.left) ident.right)

theorem charge_check (u : Computes (bit O) p) (v : Computes (bit O) a)
    (l : Computes (bit O) b) :
    Computes (bit O) (fun i => charge (test (sample (p i))) (a i) (b i)) := by
  apply countLevelPC (T:=fun i => Hit (test (sample (p i))) (a i) (b i)) _ l
    (fun _ _ => hit_level)
  exact ((levelPC (l.ap ident.left) ident.right).both
    (stage_check (u.ap ident.left) (v.ap ident.left) (l.ap ident.left) ident.right)).congr
    fun _ => (slice_iff (stageL _ _ _) _).symm

theorem same_stage {Y : Real M} (h : Agree X Y n) (j : N M) (r : Real M) :
    stage (test X) j n r ↔ stage (test Y) j n r := by
  rw [replay,replay]
  apply exists_congr
  intro k
  apply and_congr_right
  intro l
  exact accept_local (h.mono (by rw [Cyl,lo_tab]; exact ltS.mp l)) j

theorem exact_mass (X : Real M) (j n : N M) :
    charge (test (sample (Cyl X n))) j n = charge (test X) j n ∧
    stretch (charge (test X) j n) (S j) ≤ pow n := by
  refine ⟨?_,paid (mark X) j n⟩
  have e : stage (test X) j n = stage (test (sample (Cyl X n))) j n :=
    funext fun r => propext (same_stage (agreeCyl (sample_mem _)) j r)
  exact congrArg (fun P => size P n) e.symm

/-- Pairs from an internal list of first coordinates, with variable sections. -/
def Pairs (Q : N M → N M → Prop) (d z : N M) :=
  ∃ i w, z = cp i w ∧ i < d ∧ Q i w

theorem pairsD {Q : N M → N M → Prop} (v : SeqDef M Q) : SeqDef M (Pairs Q) := by
  intro Γ A i j a b
  apply D.exN
  apply D.exN
  let h := (Num.norm (V.last A)).up
  let w := Num.norm (V.last A.up)
  exact (b.up.up.eq (h.cp w)).and ((h.lt a.up.up).and (v h w))

theorem pairs_bound {Q : N M → N M → Prop}
    (l : ∀ i w, Q i w → Level n w) (d : N M) :
    Bounded (Pairs Q d) := by
  refine ⟨S (cp d (lastWord n)),?_⟩
  rintro _ ⟨i,w,rfl,t,h⟩
  exact ltS.mpr (cpMono (.inr t) (level_le _ _ (l _ _ h)))

theorem pairs_paid {Q : N M → N M → Prop} (v : SeqDef M Q)
    (l : ∀ i w, Q i w → Level n w) (d k : N M)
    (p : ∀ i, i < d → stretch (count (Q i)) k ≤ pow n) :
    stretch (count (Pairs Q d)) k ≤ stretch d n := by
  have a : SeqDef M (Pairs Q) := pairsD v
  have b (i) := counted (a.row i) (pairs_bound l i)
  apply D.ind (r:=fun i => i ≤ d → stretch (count (Pairs Q i)) k ≤ stretch i n) _ _ _ d (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((stretchD (a.size i) (Num.const _)).le
      (stretchD i (Num.const _)))
  · intro _
    have h : count (Pairs Q 0) = 0 :=
      (Card.zero (fun _ ⟨_,_,_,e,_⟩ => lt0 _ e)).value
    rw [h,zero_stretch,zero_stretch]
    exact refl _
  intro i ih u
  let R := fun z => ∃ w, Q i w ∧ cp i w = z
  have c : Card R (count (Q i)) :=
    (finite_level (v.row i) (l i)).map (f:=cp i) (graph_exists (by fd))
      (fun _ _ _ _ h => (cp_inj h).2) (fun _ => Iff.rfl)
  have g : count (Pairs Q (S i)) = plus (count (Pairs Q i)) (count (Q i)) := by
    apply Card.value
    apply (b i).add c
    · rintro _ ⟨j,w,rfl,e,_⟩ ⟨_,_,h⟩
      exact ne_of_lt e (cp_inj h).1.symm
    intro z
    constructor
    · rintro ⟨j,w,rfl,e,t⟩
      rcases ltS.mp e with rfl|q
      · exact .inr ⟨_,t,rfl⟩
      exact .inl ⟨_,_,rfl,q,t⟩
    rintro (⟨j,w,rfl,e,t⟩|⟨w,t,rfl⟩)
    · exact ⟨_,_,rfl,trans e (next _),t⟩
    exact ⟨_,_,rfl,next _,t⟩
  rw [g,stretch_add,show S i = plus i 1 by rw [show (1:N M) = S 0 from rfl,ps,p0],stretch_add]
  exact sum_mono (ih (ll (.inr (next _)) u)) (p _ (Sle.mp u))

/-- Product fair budget for an arbitrary internal oracle table of depth m.
The first coordinate is a fair index into 2^m rows. Rows may repeat. -/
theorem joint_law (u : Inside p) (j n m : N M) :
    let Q := fun i => Hit (test (sample (p i))) j n
    stretch (count (Pairs Q (pow m))) (S j) ≤ pow (plus m n) := by
  let Q := fun i => Hit (test (sample (p i))) j n
  have v : SeqDef M Q := fun a b =>
    hitD (testD (sampleD ((FnV.fixed u).call a))) (Num.const _) (Num.const _) b
  have g := pairs_paid v (n:=n) (fun _ _ => hit_level) (pow m) (S j)
    (fun _ _ => paid (mark _) _ _)
  simp only [pow,stretch_assoc]
  exact g

end RR.Internal.Joint
