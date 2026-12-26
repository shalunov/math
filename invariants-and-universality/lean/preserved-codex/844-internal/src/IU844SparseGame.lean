import IU844Tags
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b q τ B A g D F r t p i j n k x d m H code coin S Z : M}
set_option maxHeartbeats 29000000
set_option maxRecDepth 7000

def Settled (w q τ A g D code F r : M) : Prop :=
  ∃ E, Small q τ E ∧ ∀ t v, t ∈ᵐ A → App g t v →
    Often w (MatchValue w D code F r) v → t ∈ᵐ E

def Answer (w D p F r n : M) : Prop :=
  ∃ i j e a l, App D n i ∧ Succ i j ∧ App F n e ∧ App r n a ∧ PairCode w D e a l ∧ App p j l

def Answers (w D p F r : M) : Prop := ∀ n, n ∈ᵐ w → Answer w D p F r n

def Clears (D p F : M) : Prop :=
  ∀ i j e x, App D i j → App p j x → App F i e → i ∈ᵐ e ∧ x ∈ᵐ e

def Demands (D f p : M) : Prop :=
  ∀ i j x, App D i j → App f i x → App p j x

def Progress (w c q τ A g D code p : M) : Prop :=
  ∃ F r, Maps F w w ∧ r ∈ᵐ c ∧ Answers w D p F r ∧ Clears D p F ∧
    Settled w q τ A g D code F r

def SparsePayoff (w c q τ A g D code Z : M) : Prop :=
  ∀ p, p ∈ᵐ Z ↔ Maps p w w ∧ ¬ Progress w c q τ A g D code p

theorem FO.settled (w q τ A g D code : M) :
    Internal₂ (Settled w q τ A g D code) := by
  intro α F r hf hr
  have hf₆ := FO.lift (FO.lift₅ hf)
  have hr₆ := FO.lift (FO.lift₅ hr)
  unfold Settled Often Sub
  repeat' first | apply FO.small | apply FO.matchValue | in_step

theorem FO.answers (w D : M) : Internal₃ (Answers w D) := by
  intro α p F r hp hf hr
  have hp₆ := FO.lift (FO.lift₅ hp)
  have hf₆ := FO.lift (FO.lift₅ hf)
  have hr₆ := FO.lift (FO.lift₅ hr)
  unfold Answers Answer
  repeat' first | apply FO.pairCode | apply FO.succ | in_step

theorem FO.clears (D : M) : Internal₂ (Clears D) := by
  intro α p F hp hf
  unfold Clears
  inside

theorem FO.demands (D : M) : Internal₂ (Demands D) := by
  intro α f p hf hp
  unfold Demands
  inside

theorem AD.sparseGame (ad : AD w) (zf : ZF M) (c q τ A g D code : M) :
    ∃ Z, SparsePayoff w c q τ A g D code Z ∧
      ((∃ S, Wins w Z S True) ∨ (∃ S, Wins w Z S False)) := by
  obtain ⟨B,hb⟩ := zf.mapsSpace w w
  obtain ⟨Z,hz⟩ := zf.sep (fun p => ¬ Progress w c q τ A g D code p) B (by
    unfold Progress
    repeat' first | apply FO.maps | apply FO.answers | apply FO.clears | apply FO.settled | in_step)
  have pay : SparsePayoff w c q τ A g D code Z := by
    intro p
    rw [hz p,hb p]
  exact ⟨Z,pay,ad Z (fun p h => ((pay p).1 h).1)⟩

theorem Clears.up (cl : Clears D p F) (mp : Maps p w w) (mf : Maps F w w)
    (hd : DoubleRun w D) {e : M} (app : App F i e) : i ∈ᵐ e := by
  have iw := mf.1.domain app
  obtain ⟨j,dj⟩ := hd.1.1.total iw
  obtain ⟨x,px⟩ := mp.1.total (hd.1.2 i j iw dj)
  exact (cl i j e x dj px app).1

theorem Maps.settle (mf : Maps F w w) (zf : ZF M) (hw : Omega w) (hc : Cantor w c)
    (hf : Fair w c coin) (hd : DoubleRun w D) (inj : InjectiveGraph code)
    (hz : RawZero w c coin q τ) (dom : Outside w c B A)
    (read : ReadsAll w B A g) (cont : ContinuousRead w A g) :
    ∃ r, r ∈ᵐ c ∧ Settled w q τ A g D code F r := by
  obtain ⟨r,E,rc,small,ok⟩ := (mf.rareMatch zf hw hd inj c).thin zf hw hc hf hz dom read cont
  exact ⟨r,rc,E,small,ok⟩

theorem Wins.progress (win : Wins w Z S False)
    (pay : SparsePayoff w c q τ A g D code Z) (mp : Maps p w w) (fl : Follows w S p False) :
    Progress w c q τ A g D code p := by
  by_contra no
  exact (win.2 p mp fl).1 ((pay p).2 ⟨mp,no⟩)

end IU844
