import RR.ModelBoundary

/-! An oracle test with a computable joint cylinder list. We use the certificate
entry of the native evaluator. On a word of length n every accepted computation
has a table with all oracle queries below n, including when n is nonstandard.
Thus we can compute the charge filter using just a word of the same length
from the input oracle. The unrestricted oracle test pays for the resulting
subtest. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Joint
universe u
variable {M : Model.{u}}
open Classical Computes IU8114.Finite IU8114.Oracle
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {X Y O W r : Real M} {p q a b c d : Fn M} {i j n m t e w : N M}

theorem verified_local (h : Agree X Y (lo t)) : Verified X t ↔ Verified Y t := by
  have eq (a i z : N M) (u : Row t a i z) : Rule X t a i z ↔ Rule Y t a i z := by
    simp only [Rule,h i (range_row u).2.1]
  exact ⟨fun f _ _ _ l => (eq _ _ _ l).mp (f _ _ _ l),
    fun f _ _ _ l => (eq _ _ _ l).mpr (f _ _ _ l)⟩

theorem cert_local (h : Agree X Y n) (l : t < n) (e j : N M) :
    output X (cp 0 e) j t = output Y (cp 0 e) j t := by
  have v := verified_local (t:=lo t) (h.mono (ll (lo_le _) (ll (lo_le _) (.inr l))))
  simp only [output,certReport,lo_cp,hi_cp,ite_true,v]

theorem seen_local (h : Agree X Y n) (e j : N M) :
    Seen X (cp 0 e) j n = Seen Y (cp 0 e) j n := by
  funext z
  apply propext
  constructor
  · rintro ⟨t,l,v⟩
    exact ⟨t,l,by rwa [cert_local h l] at v⟩
  rintro ⟨t,l,v⟩
  exact ⟨t,l,by rwa [cert_local h l]⟩

/-- The numerical test on a pair of words, written with the oracle still visible. -/
def Accept (X : Real M) (j w : N M) :=
  ∃ e, e < lo w ∧ cp 0 e < lo w ∧ Oracle.Fits X j (cp 0 e) (lo w) ∧
    Seen X (cp 0 e) (plus j (S (cp 0 e))) (lo w) (sample w)

theorem accept_local (h : Agree X Y (lo w)) (j : N M) :
    Accept X j w ↔ Accept Y j w := by
  simp only [Accept,Oracle.Fits,seen_local h]

theorem table_check (u : Computes (bit O) p) (v : Computes (bit O) a) :
    Check (bit O) (fun i => Verified (sample (p i)) (a i)) := by
  apply Check.congr (P:=fun z => ∀ e, e < lo (a z) → ∀ i, i < lo (a z) →
    ∀ y, y < lo (a z) → Row (a z) e i y → Rule (sample (p z)) (a z) e i y)
  · apply checkEvery _ v.left
    apply checkEvery _ (v.ap ident.left).left
    apply checkEvery _ (v.ap ident.left.left).left
    have t := v.ap ident.left.left.left
    apply impliesPC (rowPC t ident.left.left.right ident.left.right ident.right)
    have s := selectPC (Check.eq ident.left.left.right.left (kon 0))
      (Check.eq ident.right (samplePC (u.ap ident.left.left.left) ident.left.right))
      (rulePC t ident.left.left.right ident.left.right ident.right)
    apply s.congr
    intro z
    by_cases l : lo (hi (lo (lo z))) = 0 <;> simp only [Rule,l,ite_true,ite_false]
  exact fun _ => ⟨fun h e i y l => h e (range_row l).1 i (range_row l).2.1 y
    (range_row l).2.2 l,fun h e _ i _ y _ => h e i y⟩

theorem output_check (u : Computes (bit O) p) (v : Computes (bit O) a)
    (s : Computes (bit O) b) (l : Computes (bit O) c) :
    Computes (bit O) (fun i => output (sample (p i)) (cp 0 (a i)) (b i) (c i)) := by
  simp only [output,lo_cp,hi_cp,ite_true,certReport]
  have z := (kon (o:=bit O) 1).pair l.right.right
  apply (((table_check u l.left).both
    (rowPC l.left v (s.pair l.right.left) z)).choose z (kon 0)).cong
  intro i
  congr 1

theorem seen_check (u : Computes (bit O) p) (v : Computes (bit O) a)
    (s : Computes (bit O) b) (l : Computes (bit O) c) (w : Computes (bit O) d) :
    Check (bit O) (fun i => Seen (sample (p i)) (cp 0 (a i)) (b i) (c i) (sample (d i))) := by
  have g := output_check (u.ap ident.left) (v.ap ident.left) (s.ap ident.left) ident.right
  unfold Seen
  apply checkSome _ l
  exact (Check.eq g.left (kon 1)).both ((Check.le g.right.left (l.ap ident.left)).both
    (inCylPC (w.ap ident.left) g.right))

theorem fits_check (u : Computes (bit O) p) (j : Computes (bit O) a)
    (e : Computes (bit O) b) (n : Computes (bit O) c) :
    Check (bit O) (fun i => Oracle.Fits (sample (p i)) (a i) (cp 0 (b i)) (c i)) := by
  let k := fun i => plus (a i) (S (cp 0 (b i)))
  have g : Computes (bit O) k := j.add ((kon 0).pair e).succ
  have d : Computes (bit O) (fun i =>
      size (Seen (sample (p i)) (cp 0 (b i)) (k i) (c i)) (c i)) := by
    apply countLevelPC (T:=fun i =>
      slice (Seen (sample (p i)) (cp 0 (b i)) (k i) (c i)) (c i)) _ n
      (fun _ _ ⟨r,h,_⟩ => ⟨r,h⟩)
    exact ((levelPC (n.ap ident.left) ident.right).both
      (seen_check (u.ap ident.left) (e.ap ident.left) (g.ap ident.left)
        (n.ap ident.left) ident.right)).congr fun _ => (slice_iff (seenL _ _ _ _) _).symm
  exact Check.le (shiftPC d g.succ) (shiftPC (kon 1) n)

theorem accept_check (u : Computes (bit O) p) (v : Computes (bit O) a)
    (z : Computes (bit O) b) :
    Check (bit O) (fun i => Accept (sample (p i)) (a i) (b i)) := by
  unfold Accept
  apply checkSome _ z.left
  have g := (kon (o:=bit O) 0).pair ident.right
  have l := (z.ap ident.left).left
  exact (Check.lt g l).both
    ((fits_check (u.ap ident.left) (v.ap ident.left) ident.right l).both
      (seen_check (u.ap ident.left) ident.right ((v.ap ident.left).add g.succ)
        l (z.ap ident.left)))

theorem stream (X : Real M) :
    ∃ W, TLe W X ∧ ∀ j w, Mark W j w ↔ Accept X j w := by
  have a := Computes.tab (r:=fun _ => bit X) (o:=bit X) ident.right.left
    ((Computes.self (bitIn X)).ap ident.right)
  obtain ⟨W,g,d⟩ := check_real (accept_check a ident.left ident.right)
  refine ⟨W,g,fun j w => (d (cp j w)).trans ?_⟩
  simp only [lo_cp,hi_cp]
  exact (accept_local (agreeCyl (sample_mem (Cyl X (lo w)))) j).symm

theorem paid (h : ∀ j w, Mark W j w ↔ Accept X j w) : Budget W := by
  obtain ⟨U,_,m⟩ := Oracle.build X
  intro j n
  have sub : ∀ r, stage W j n r → stage U j n r := by
    rintro r ⟨w,l,a,c⟩
    obtain ⟨e,_,q⟩ := (h j w).mp a
    exact ⟨w,l,(m j w).mpr ⟨cp 0 e,q⟩,c⟩
  exact ll (stretch_mono _ (size_mono (stageR _ _ _) (stageR _ _ _) n sub))
    (all_bounds m j n)

/-- Every native enumerator compiles into the certificate fragment, with
one internal shift valid simultaneously for all levels and output tapes. -/
theorem captures (h : ∀ j w, Mark W j w ↔ Accept X j w)
    {U : Real M} (v : Computes (bit X) p) (d : Enumerates p U) (b : Budget U) :
    ∃ k, ∀ j r, OpenAt U (plus j k) r → OpenAt W j r := by
  obtain ⟨e,g⟩ := Finite.compile v
  let f := cp (0 : N M) e
  have sub (j n) : ∀ r, Seen X f j n r → stage U j n r := by
    rintro r ⟨t,_,a,l,c⟩
    exact ⟨_,l,(cert_emits g d _ _).mpr ⟨t,a,rfl⟩,c⟩
  refine ⟨S f,fun j y a => ?_⟩
  obtain ⟨w,m,c⟩ := a
  obtain ⟨t,q,z⟩ := (cert_emits g d _ _).mp m
  have o : LevelOpen X f (plus j (S f)) y := ⟨t,q,by rwa [z]⟩
  obtain ⟨n,l⟩ := (seen_iff _ _ _ _).mp o
  let i := plus n (S f)
  have r : f < i := tll (next f) (leQ _ _)
  refine ⟨Cyl y i,(h _ _).mpr ⟨e,?_,?_,?_,?_⟩,own _ _⟩
  · rw [Cyl,lo_tab]; exact llt (cpR _ _) r
  · rw [Cyl,lo_tab]; exact r
  · rw [Cyl,lo_tab]
    exact ll (stretch_mono _ (size_mono (seenR _ _ _ _) (stageR _ _ _) i
      (sub (plus j (S f)) i))) (b _ i)
  rw [Cyl,lo_tab]
  exact seenL _ _ _ _ y _ (agreeCyl (sample_mem (Cyl y i))) (seen_mono (leP _ _) l)

def JointOpen (X : Real M) (j : N M) (r : Real M) :=
  ∃ v w, lo v = lo w ∧ InCyl X v ∧ Accept (sample v) j w ∧ InCyl r w

theorem exact_open (h : ∀ j w, Mark W j w ↔ Accept X j w) (j : N M) (r : Real M) :
    JointOpen X j r ↔ OpenAt W j r := by
  constructor
  · rintro ⟨v,w,e,l,d,c⟩
    have t := l.same (sample_mem v)
    rw [e] at t
    exact ⟨w,(h _ _).mpr ((accept_local t j).mpr d),c⟩
  rintro ⟨w,m,c⟩
  refine ⟨Cyl X (lo w),w,lo_tab _ _,own _ _,
    (accept_local (agreeCyl (sample_mem (Cyl X (lo w)))) j).mp ((h _ _).mp m),c⟩

theorem universal (X : Real M) :
    ∃ W : Real M, TLe W X ∧ Budget W ∧
      (∀ j w, Mark W j w ↔ Accept X j w) ∧
      (∀ j r, JointOpen X j r ↔ OpenAt W j r) ∧
      (∀ r, MartinLof X r ↔ ¬∀ j, JointOpen X j r) ∧
      (∀ j r, ¬JointOpen X j r → MartinLof X r) := by
  obtain ⟨W,t,h⟩ := stream X
  refine ⟨W,t,paid h,h,exact_open h,fun r => ?_,?_⟩
  · constructor
    · intro g d
      obtain ⟨j,l⟩ := g _ W (emitAllPC t) (registers W) (paid h)
      exact l ((exact_open h j r).mp (d j))
    intro g p U v d b
    obtain ⟨j,l⟩ := Classical.not_forall.mp g
    obtain ⟨k,a⟩ := captures h v d b
    exact ⟨_,fun w => l ((exact_open h _ _).mpr (a j r w))⟩
  intro j r l p U v d b
  obtain ⟨k,a⟩ := captures h v d b
  exact ⟨_,fun w => l ((exact_open h _ _).mpr (a j r w))⟩

end RR.Internal.Joint
