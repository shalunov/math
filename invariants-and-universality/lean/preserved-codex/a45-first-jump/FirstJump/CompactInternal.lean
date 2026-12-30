import FirstJump.TrialsInternal
import FirstJump.JointInternal

/-! Section 6 in the model, from the attaining core and the analytic
cuts. Open covers of the comparison event are only required when a
strict sublevel leaves room for outer regularity. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal RR.Internal.Reading
open FirstJump.RecoveryInternal FirstJump.MassInternal FirstJump.SlackInternal
open FirstJump.TrialsInternal FirstJump.PackedInternal FirstJump.SimulationInternal
noncomputable section
namespace FirstJump.CompactInternal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500

theorem cut_sample {U x : Real M} {d l : N M} (h : ¬Cut true U d x l) :
    ¬Cut true U d (sample (Cyl x l)) (lo (Cyl x l)) := by
  have q : Agree x (sample (Cyl x l)) l := agreeCyl (sample_mem _)
  have r (P : Real M → Prop) : onBlock P x l = onBlock P (sample (Cyl x l)) l := by
    funext y
    exact propext ⟨fun ⟨a,v⟩ => ⟨fun i t => (q i t).symm.trans (a i t),v⟩,
      fun ⟨a,v⟩ => ⟨fun i t => (q i t).trans (a i t),v⟩⟩
  rw [show lo (Cyl x l) = l by rw [Cyl,lo_tab]]
  rintro ⟨n,v,t,u⟩
  apply h
  refine ⟨n,v,t,?_⟩
  unfold amt
  rw [r,r]
  exact u

abbrev Row (M : Model.{u}) := N M → Real M → Real M → Real M → Prop

/-- On each successful outer tape the inner high-density set can
depend on that tape and on the locally computed representative. -/
def Inner (f U y : Real M) (i a l : N M) (T : Real M → Real M) (D : Row M) :=
  ∀ r t, ¬OpenAt U 0 (join r t) →
    ∃ u V, Finite.Implements (join f (join r t)) i (bit u) ∧
      ¬Cut true V (S (S b)) y l ∧
      ∀ s, ¬OpenAt V 0 s → ∃ g A, Finite.Implements (join u s) a g ∧
        Enumerates g A ∧ ∀ n, OpenAt A n (T r) ∧
          ∀ d, Thin (fun z => OpenAt A n z ∧ ¬D n (join r t) s z) d

def Covers (G : Cuts M) (tag : N M) (x z : Real M) (p c : N M) (D : Row M) :=
  ∀ n q a h, G (cp tag (cp (cp n q) (cp a h))) x z →
    ∃ W : Real M,
      (∀ r t s u, InCyl (join r t) p → InCyl s c → selected q r u →
        D n (join r t) s u → OpenAt W (cp n q) (join (join (join r t) s) u)) ∧
      ¬ Above W (exponent p c) (cp n q) a h

def Separates (G : Cuts M) (tag : N M) (x z : Real M) (T : Real M → Real M) :=
  ∀ y, y ≠ z → ∃ n, ∀ q, HitInternal.Matches T q →
    G (cp tag (cp (cp n q) (cp 1 two))) x y

variable {G : Cuts M} {z x f U X Y E : Real M} {i a l k tag : N M}
variable {D : Row M} {T : Real M → Real M}

theorem upper (outer : ¬Cut true U costDepth X k)
    (inner : Inner f U Y i a l T D)
    (cov : Covers G tag x z (Cyl X k) (Cyl Y l) D)
    (eq : ∀ n q r t s u, OpenAt E (cp n q) (join (join (join r t) s) u) ↔
      packed f i a (Cyl X k) (Cyl Y l) n q r t s u) :
    retains G tag x E (exponent (Cyl X k) (Cyl Y l)) z := by
  intro n q v h r e g pos cut
  obtain ⟨W,c,mx⟩ := cov n q v h cut
  apply mx
  apply BoundInternal.packed_bound (target:=D n) (b:=S (S b)) (w:=w)
    (eq n q) (cut_sample outer) _ c (SlackInternal.above_of_gap g pos)
  intro R hr
  obtain ⟨r,t,rfl⟩ := BoundInternal.split_exists R
  obtain ⟨u,V,j,nc,d⟩ := inner r t hr
  refine ⟨V,cut_sample nc,fun s hs p => ?_⟩
  obtain ⟨g,A,hg,hA,hit⟩ := d s hs
  simpa only [nested_exact j hg hA] using (hit n).2 p

theorem hit (ad : AD M) (d : MapD T)
    (ct : ∀ h, Thin (fun r => ¬HitInternal.ContinuousAt T r) h)
    (outer : ¬Cut true U costDepth X k) (inner : Inner f U Y i a l T D)
    (eq : ∀ n q r t s u, OpenAt E (cp n q) (join (join (join r t) s) u) ↔
      packed f i a (Cyl X k) (Cyl Y l) n q r t s u) (n : N M) :
    ∃ q, HitInternal.Matches T q ∧
      Above E (exponent (Cyl X k) (Cyl Y l)) (cp n q) m b := by
  have p (r t) (hr : ¬OpenAt U 0 (join r t)) :
      ∃ V, ¬Cut true V (S (S b)) Y l ∧
        ∀ s, ¬OpenAt V 0 s → nested f i a n (join (join (join r t) s) (T r)) := by
    obtain ⟨u,V,j,nc,e⟩ := inner r t hr
    refine ⟨V,nc,fun s hs => ?_⟩
    obtain ⟨g,A,hg,hA,u⟩ := e s hs
    exact (nested_exact j hg hA n).mpr (u n).1
  obtain ⟨W,r,s⟩ := JointInternal.good (b:=b) (w:=w) ad d ct outer p
  exact HitInternal.exists_matching_above d s r pow_b (eq n)


/-- The opposition chooses n before the matching table is produced.
The table lengths may both depend on n. -/
theorem unique (ad : AD M) (d : MapD T)
    (ct : ∀ h, Thin (fun r => ¬HitInternal.ContinuousAt T r) h)
    (outer : ¬Cut true U costDepth X k) (inner : Inner f U Y i a l T D)
    (cov : Covers G tag x z (Cyl X k) (Cyl Y l) D)
    (sep : Separates G tag x z T)
    (eq : ∀ n q r t s u, OpenAt E (cp n q) (join (join (join r t) s) u) ↔
      packed f i a (Cyl X k) (Cyl Y l) n q r t s u) (y : Real M) :
    retains G tag x E (exponent (Cyl X k) (Cyl Y l)) y ↔ y = z := by
  constructor
  · intro accept
    apply Classical.byContradiction; intro ne
    obtain ⟨n,v⟩ := sep y ne
    obtain ⟨q,matchq,obs⟩ := hit ad d ct outer inner eq n
    exact accept n q 1 two m b gap_quarter obs (v q matchq)
  rintro rfl
  exact upper outer inner cov eq

theorem recover_trials (ad : AD M) (dg : Defined G) (op : OpenCuts G) :
    ∃ K, ∀ x, TLe K x →
      ∀ (f z U X Y : Real M) (i a l k tag : N M) (T : Real M → Real M) (D : Row M),
      MapD T → (∀ h, Thin (fun r => ¬HitInternal.ContinuousAt T r) h) →
      ¬Cut true U costDepth X k → Inner f U Y i a l T D →
      Covers G tag x z (Cyl X k) (Cyl Y l) D → Separates G tag x z T →
      (∃ p W, Computes (bit (join x f)) p ∧ Enumerates p W ∧
        ∀ y, ¬OpenAt W 0 y ↔ y = z) ∧ TLe z (join x f) := by
  obtain ⟨K,r⟩ := closed_trials dg op
  refine ⟨K,fun x u f z U X Y i a l k tag T D d ct outer inner cov sep => ?_⟩
  obtain ⟨g,E,h,e,eq⟩ := packed_test f i a (Cyl X k) (Cyl Y l)
  obtain ⟨p,W,b,c,v⟩ := r x u tag f E g _ h e (exponentPC _ _ _)
  have q (y) := (v y).trans (unique ad d ct outer inner cov sep eq y)
  exact ⟨⟨p,W,b,c,q⟩,compute_open b c q⟩

theorem trials (ad : AD M) (dg : Defined G) (op : OpenCuts G) :
    ∃ K, ∀ x, TLe K x →
      ∀ (f z U X Y : Real M) (i a l k tag : N M) (T : Real M → Real M) (D : Row M),
      MapD T → (∀ h, Thin (fun r => ¬HitInternal.ContinuousAt T r) h) →
      ¬Cut true U costDepth X k → Inner f U Y i a l T D →
      Covers G tag x z (Cyl X k) (Cyl Y l) D → Separates G tag x z T →
      TLe x f → TLe (jump x) (join x z) →
      (∃ p W, Computes (bit (join x f)) p ∧ Enumerates p W ∧
        ∀ y, ¬OpenAt W 0 y ↔ y = z) ∧ TLe z (join x f) ∧ TLe (jump x) f := by
  obtain ⟨K,r⟩ := recover_trials ad dg op
  refine ⟨K,fun x u f z U X Y i a l k tag T D d ct outer inner cov sep low high => ?_⟩
  obtain ⟨p,t⟩ := r x u f z U X Y i a l k tag T D d ct outer inner cov sep
  exact ⟨p,t,high.trans (join_le low (t.trans (join_le low (TLe.refl _))))⟩

end FirstJump.CompactInternal
