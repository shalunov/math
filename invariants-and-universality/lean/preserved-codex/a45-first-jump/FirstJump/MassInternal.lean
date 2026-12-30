import FirstJump.CutsInternal

/-! Positive threshold tests from a uniformly enumerated internal open
family. Denominators and all finite searches live in the given model. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace FirstJump.MassInternal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {f W : Real M} {p a b c k : Fn M} {j n t w : N M}

def Issued (p : Fn M) (j n w i : N M) :=
  let v := p (cp j i)
  v = cp 1 (hi v) ∧ lo (hi v) ≤ n ∧ InCyl (sample w) (hi v)

def Live (p : Fn M) (j n t w : N M) :=
  Level n w ∧ ∃ i, i < t ∧ Issued p j n w i

theorem issuedPC (h : Computes (bit f) p) (u : Computes (bit f) a)
    (v : Computes (bit f) b) (q : Computes (bit f) c) (s : Computes (bit f) k) :
    Check (bit f) (fun i => Issued p (a i) (b i) (c i) (k i)) := by
  have r := h.ap (u.pair s)
  exact (Check.eq r ((kon 1).pair r.right)).both
    ((Check.le r.right.left v).both (inCylPC q r.right))

theorem livePC (h : Computes (bit f) p) (u : Computes (bit f) a)
    (v : Computes (bit f) b) (q : Computes (bit f) c) (s : Computes (bit f) k) :
    Check (bit f) (fun i => Live p (a i) (b i) (c i) (k i)) :=
  (levelPC v s).both (checkSome (T:=fun i t => Issued p (a i) (b i) (k i) t)
    (issuedPC h (u.ap ident.left) (v.ap ident.left) (s.ap ident.left) ident.right) q)

theorem countPC (h : Computes (bit f) p) (u : Computes (bit f) a)
    (v : Computes (bit f) b) (q : Computes (bit f) c) :
    Computes (bit f) (fun i => count (Live p (a i) (b i) (c i))) :=
  countLevelPC (T:=fun i => Live p (a i) (b i) (c i))
    (livePC h (u.ap ident.left) (v.ap ident.left) (q.ap ident.left) ident.right)
    v (fun _ _ g => g.1)

theorem hit_iff (e : Enumerates p W) :
    Hit W j n w ↔ Level n w ∧ ∃ i, Issued p j n w i := by
  rw [show Hit W j n = slice (stage W j n) n from rfl,slice_iff (stageL _ _ _)]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨b,l,m,r⟩
    obtain ⟨i,h⟩ := (e _ _).mp m
    exact ⟨i,by simp only [Issued,h,hi_cp,true_and]; exact ⟨l,r⟩⟩
  rintro ⟨i,h,l,r⟩
  exact ⟨_,l,(e _ _).mpr ⟨i,h⟩,r⟩

theorem count_le (h : Computes (bit f) p) (e : Enumerates p W) :
    count (Live p j n t) ≤ charge W j n := by
  have d : LocalPred M (Live p j n t) := (livePC h (kon j) (kon n) (kon t) ident).localPred
  have b : Bounded (Live p j n t) := ⟨S (lastWord n),fun w l => ltS.mpr (level_le _ _ l.1)⟩
  apply (counted d b).subset (hit_count W j n)
  rintro w ⟨l,i,_,q⟩
  exact (hit_iff e).mpr ⟨l,i,q⟩

/-- At each level there is a common finite enumeration horizon. Its
existence requires the internal finite bound, not external finiteness. -/
theorem attained (h : Computes (bit f) p) (e : Enumerates p W) (j n : N M) :
    ∃ t, count (Live p j n t) = charge W j n := by
  have d : SeqDef M (Issued p j n) := by
    intro Γ A w t u v
    have g := (issuedPC h (kon j) (kon n) ident.left ident.right).localPred (u.cp v)
    simpa only [lo_cp,hi_cp] using g
  let k := fun w => minim (Issued p j n w)
  have a : Inside k := graph_exists (minD (P:=fun x => Issued p j n (asN M x))
    (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨b,g⟩ := finite_bound a (S (lastWord n))
  refine ⟨S b,congrArg count (funext fun w => propext ?_)⟩
  rw [hit_iff e]
  apply and_congr_right
  intro l
  exact ⟨fun ⟨i,_,r⟩ => ⟨i,r⟩,fun r => ⟨k w,ltS.mpr (g _ (ltS.mpr (level_le _ _ l))),
    (min_spec (SeqDef.row d w) r).1⟩⟩

def Above (W : Real M) (scale : Fn M) (j m d : N M) :=
  ∃ n, stretch m n < stretch (charge W j n) (plus d (scale j))

def Witness (p scale : Fn M) (j m d n t : N M) :=
  stretch m n < stretch (count (Live p j n t)) (plus d (scale j))

theorem positive_iff (h : Computes (bit f) p) (e : Enumerates p W)
    (scale : Fn M) (j m d : N M) :
    Above W scale j m d ↔ ∃ n t, Witness p scale j m d n t := by
  constructor
  · rintro ⟨n,l⟩
    obtain ⟨t,q⟩ := attained h e j n
    exact ⟨n,t,by unfold Witness; rwa [q]⟩
  rintro ⟨n,t,l⟩
  exact ⟨n,tll l (stretch_mono _ (count_le h e))⟩

theorem threshold (h : Computes (bit f) p) (e : Enumerates p W) (s : Computes (bit f) k) :
    ∃ P : N M → N M → Prop, Check (bit f) (fun i => P (lo i) (hi i)) ∧
      ∀ j m d, Above W k j m d ↔ ∃ t, P (cp j (cp m d)) t := by
  let P := fun i t => Witness p k (lo i) (lo (hi i)) (hi (hi i)) (lo t) (hi t)
  refine ⟨P,Check.lt (shiftPC ident.left.right.left ident.right.left)
    (shiftPC (countPC h ident.left.left ident.right.left ident.right.right)
      (ident.left.right.right.add (s.ap ident.left.left))),fun j m d => ?_⟩
  rw [positive_iff h e]
  simp only [P,lo_cp,hi_cp]
  exact ⟨fun ⟨n,t,a⟩ => ⟨cp n t,by rwa [lo_cp,hi_cp]⟩,fun ⟨t,a⟩ => ⟨_,_,a⟩⟩

open FirstJump.RecoveryInternal

/-- Exact comparison between an observation and a dyadic threshold. The
scaling exponent represents the inverse masses of the conditioning cells. -/
def excited (W : Real M) (k : Fn M) (i : N M) :=
  Above W k (lo i) (lo (hi i)) (hi (hi i))

def filterCuts (G : Cuts M) (x W : Real M) (k : Fn M) (w : Real M) :=
  ∀ i, excited W k i → ¬ G i x w

theorem effectively_closed {G : Cuts M} (d : Defined G) (o : OpenCuts G) :
    ∃ K, ∀ x, TLe K x → ∀ (f W : Real M) (p k : Fn M),
      Computes (bit f) p → Enumerates p W → Computes (bit f) k →
      ∃ a U, Computes (bit (join x f)) a ∧ Enumerates a U ∧
        ∀ w, ¬ OpenAt U 0 w ↔ filterCuts G x W k w := by
  obtain ⟨K,g⟩ := RecoveryInternal.effectively_closed d o
  refine ⟨K,fun x u f W p k h e s => ?_⟩
  let P := fun i t => Witness p k (lo i) (lo (hi i)) (hi (hi i)) (lo t) (hi t)
  have chk : Check (bit f) (fun i => P (lo i) (hi i)) :=
    Check.lt (shiftPC ident.left.right.left ident.right.left)
      (shiftPC (countPC h ident.left.left ident.right.left ident.right.right)
        (ident.left.right.right.add (s.ap ident.left.left)))
  obtain ⟨a,U,l,v,b⟩ := g x u f P chk
  refine ⟨a,U,l,v,fun w => (b w).trans (forall_congr' fun i => ?_)⟩
  apply imp_congr _ Iff.rfl
  rw [excited,positive_iff h e]
  exact ⟨fun ⟨t,r⟩ => ⟨_,_,r⟩,fun ⟨n,t,r⟩ => ⟨cp n t,by unfold P; rwa [lo_cp,hi_cp]⟩⟩
end FirstJump.MassInternal
