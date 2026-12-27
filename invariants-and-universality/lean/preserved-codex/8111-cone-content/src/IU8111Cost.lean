import IU8111Board

/-! A blocking strategy sees exactly n binary choices before its nth
ban. Count all those possibilities on the model's own word levels. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


def initial (s : Fn M) := s (cp 0 0)
def branch (s : Fn M) (i : N M) (a : Real M) := later (runI s (bit a)) i
def exposed (s : Fn M) (w : N M) := ∃ i, ∃ a, Mask (branch s i a) w

variable {s : Fn M} {F : M.obj} {k a : N M}

theorem initial_eq (h : Inside s) (r : Real M) : runI s (bit r) 0 = initial s := by
  rw [playsI h (bitIn r) 0,hist_zero (runI_in h (bitIn r)) (bitIn r)]
  rfl

theorem branchD (h : Inside s) (n : Num A i) (r : RV A x) :
    Num A (fun z => branch s (i z) (x z)) := laterD (runID h r.bit) n

theorem exposures (h : Inside s) :
    ∃ U : Real M, ∀ j w, Mark U j w ↔ Mask (initial s) w ∨ exposed s w := by
  apply mark_set (fun _ w => Mask (initial s) w ∨ exposed s w)
  let w := (Num.norm (V.root M)).hi
  apply D.or (maskD (Num.const _) w)
  apply D.exN; apply D.exR
  exact maskD (branchD h (Num.norm (V.last _)).up (RV.view (V.last _))) w.up.up

theorem branch_prefix (h : Inside s) (i : N M) (r : Real M) :
    branch s i r = branch s i (unword (Cyl r (S i))) := by
  unfold branch later
  rw [I_causal h (bitIn r) (bitIn (unword (Cyl r (S i))))
    (n:=S i) (agreeCyl (unword_cyl (Cyl r (S i))))]

def lossAt (s : Fn M) (k n i j w : N M) :=
  Hit (finiteOpen (branch s i (unword j))) (rate k i) n w
def allAt (s : Fn M) (k n i : N M) := combine (lossAt s k n i) (S i)
def laterHits (s : Fn M) (k n w : N M) := ∃ i, allAt s k n i w

theorem lossAtD (h : Inside s) (k n : N M) (p : Num A i) (q : Num A j)
    {w : Γ → N M} (d : Num A w) :
    D A (fun z => lossAt s k n (i z) (j z) (w z)) :=
  hitD (finiteOpenD (branchD h p (unwordD q)))
    (((Num.const k).add p.s).add p.s) (Num.const n) d

theorem allAtD (h : Inside s) (k n : N M) : SeqDef M (allAt s k n) := by
  intro Γ A i j p q
  apply D.exN
  let w := Num.norm (V.last A)
  exact (levelD p.s.up w).and (lossAtD h k n p.up w q.up)

theorem allAt_level (s : Fn M) (k n i w : N M) (h : allAt s k n i w) :
    Level n w := by
  obtain ⟨_,_,e⟩ := h
  exact hit_level e

theorem laterPred (h : Inside s) (k n : N M) : LocalPred M (laterHits s k n) := by
  intro Γ A i p
  apply D.exN
  exact allAtD h k n (Num.norm (V.last _)) p.up

theorem laterCard (h : Inside s) (k n : N M) :
    Card (laterHits s k n) (count (laterHits s k n)) :=
  finite_level (laterPred h k n) (n:=n) (fun w ⟨i,p⟩ => allAt_level _ _ _ i w p)

theorem legal_branch (h : Inside s) (b : Blocks M F k a s) (r : Real M) :
    LegalPlay k a (runI s (bit r)) :=
  (b _ _ (runI_in h (bitIn r)) (bitIn r) (playsI h (bitIn r))).1

theorem later_cost (h : Inside s) (b : Blocks M F k a s) (n : N M) :
    stretch (count (laterHits s k n)) k ≤ pow n := by
  have d : SeqDef M (allAt s k n) := allAtD h k n
  apply geom_cover (laterCard h k n) (laterPred h k n) d (allAt_level s k n) _ (fun _ p => p)
  intro i
  have v : SeqDef M (lossAt s k n i) := fun p q => lossAtD h k n (Num.const i) p q
  apply sized_cover (m:=S i) (finite_level (SeqDef.row (F:=allAt s k n) d i)
    (allAt_level s k n i)) v (fun _ _ p => hit_level p) _ (fun _ => id)
  exact fun j _ => (legal_iff _ _).mp ((legal_branch h b (unword j)).2 i) n

theorem global_cost (h : Inside s) (b : Blocks M F k a s) {U : Real M}
    (d : ∀ j w, Mark U j w ↔ Mask (initial s) w ∨ exposed s w) : Cap U k (S a) := by
  have v := (legal_branch h b (code s)).1
  rw [initial_eq h] at v
  intro n
  have z : charge U 0 n ≤ plus (charge (finiteOpen (initial s)) 0 n)
      (count (laterHits s k n)) := by
    apply union_count (hit_count U 0 n) (hit_count _ _ _) (laterCard h k n)
      (hit_pred _ _ _) (laterPred h k n)
    rintro _ ⟨x,rfl,w,l,t,e⟩
    rcases (d _ _).mp t with m|⟨i,r,m⟩
    · exact .inl ⟨x,rfl,w,l,(finiteOpen_mark _ _ _).mpr m,e⟩
    rw [branch_prefix h i r] at m
    exact .inr ⟨i,Cyl r (S i),⟨r,rfl⟩,x,rfl,w,l,(finiteOpen_mark _ _ _).mpr m,e⟩
  apply ll (stretch_mono k z)
  rw [stretch_add,show S a = plus a 1 from by rw [show (1:N M) = S 0 from rfl,ps,p0],
    stretch_add]
  exact sum_mono (v n) (later_cost h b n)

theorem block_gives_cover (h : Inside s) (b : Blocks M F k a s) :
    OuterCap M F k (S a) := by
  obtain ⟨U,d⟩ := exposures h
  refine ⟨code s,U,?_,global_cost h b d⟩
  intro x above r member
  have v := (b _ _ (runI_in h (bitIn x)) (bitIn x) (playsI h (bitIn x))).2 r
  unfold Member at v
  rw [run_degree (codeRead h above)] at v
  rcases v member with ⟨w,m,c⟩|⟨i,w,m,c⟩
  · rw [initial_eq h] at m
    exact ⟨w,(d _ _).mpr (.inl m),c⟩
  exact ⟨w,(d _ _).mpr (.inr ⟨i,x,m⟩),c⟩

end IU8111
