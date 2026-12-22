module
public import AffineCuts14
public import IntrinsicBanks14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.AffineCuts14
open Geo ManyRow14 ManyJet14 SurfaceCount SurfaceSigns Trace14 Capture14 FibreJoint14
variable {I : Type} {b : Bool} {p m n r B : ℕ}

def sectionImage (P : ℝ→Prop) (g : Space (p+1)→Space n) : Set (Space n) :=
  {z | ∃ t, unit t ∧ P t ∧ ∃ v,cube v ∧ g (Local.put t v)=z}
def cutPlot (g : Space (p+1)→Space n) (a d : ℝ) (z : Space (p+1)) :=
  g (Local.put (affine a d (z 0)) (Fin.tail z))
@[simp] theorem cutPlot_put (g : Space (p+1)→Space n) (a d s : ℝ) (v : Space p) :
    cutPlot g a d (Local.put s v)=g (Local.put (affine a d s) v) := rfl

theorem good_at {P Q : ℝ→Prop} {a d t : ℝ} (h : GoodTime P Q a d) (ht : unit t) :
    unit (affine a d t) ∧ P (affine a d t) := by
  rcases h with ⟨rfl,ha,hp⟩|⟨h0,had,h1,hc⟩
  · simpa [affine] using And.intro ha hp
  have hv := affine_inside had ht
  exact ⟨⟨h0.trans_lt hv.1,hv.2.trans_le h1⟩,(hc _ hv).1⟩

def FibreSmooth (m : ℕ) (g : Space (p+1)→Space n) (t : ℝ) :=
  ∀v,cube v→ContDiffAt ℝ m (fun u:Space p=>g (Local.put t u)) v
def JointSmooth (m : ℕ) (g : Space (p+1)→Space n) (t : ℝ) :=
  ∀v,cube v→ContDiffAt ℝ m g (Local.put t v)
def FibreBound (r B : ℕ) (g : Space (p+1)→Space n) (t : ℝ) :=
  ∀ j (a : Index p),(∀i,a i≤r)→∀v,cube v→
    |SurfaceSigns.mixed (fun u:Space p=>g (Local.put t u) j) (letters p a) v| ≤ B

theorem cut_state {P : ℝ→Prop} {g : Space (p+1)→Space n} {a d : ℝ}
    (h : GoodTime P (JointSmooth m g) a d)
    (hc : ∀t,unit t→P t→FibreSmooth m g t) (hb : ∀t,unit t→P t→FibreBound r B g t) :
    State m 0 r B (cutPlot g a d) := by
  refine ⟨?_,?_⟩
  · intro z hz
    have smoothTail : ContDiff ℝ m (fun u: Space (p+1)=>Fin.tail u) :=
      contDiff_pi.mpr (fun j=>by change ContDiff ℝ m (fun w:Space (p+1)=>w j.succ);fun_prop)
    rcases h with ⟨rfl,ha,hp⟩|⟨h0,had,h1,hh⟩
    · have H := (hc a ha hp (Fin.tail z) (fun j=>hz j.succ)).comp z smoothTail.contDiffAt
      change ContDiffAt ℝ m (fun w => g (Local.put (a+(a-a)*w 0) (Fin.tail w))) z
      simpa only [sub_self,zero_mul,add_zero,Function.comp_def] using H
    have Hv := (hh _ (affine_inside had (hz 0))).2 (Fin.tail z) (fun j=>hz j.succ)
    have hs : ContDiff ℝ m (fun w:Space (p+1)=>Local.put (affine a d (w 0)) (Fin.tail w)) := by
      apply contDiff_pi.mpr;intro j;cases j using Fin.cases with
      | zero => change ContDiff ℝ m (fun w:Space (p+1)=>a+(d-a)*w 0);fun_prop
      | succ j => change ContDiff ℝ m (fun w:Space (p+1)=>w j.succ);fun_prop
    exact Hv.comp z hs.contDiffAt
  intro j k hk e he z hz
  have ek : k=0 := by omega
  subst k
  have hh := good_at h (hz 0)
  have HV := hb _ hh.1 hh.2 j e he (Fin.tail z) (fun j=>hz j.succ)
  have tr := congrFun (tab_word (letters p e) (fun u=>cutPlot g a d u j) (z 0)) (Fin.tail z)
  change SurfaceSigns.mixed _ _ (Local.put (z 0) (Fin.tail z)) = _ at tr
  rw [ManyCapture14.put_tail] at tr
  change |SurfaceSigns.mixed _ ((letters p e).map Fin.succ) z|≤B
  rw [tr]
  exact HV

def cutBank [Fintype I] (g : (I→ℝ)→Space (p+1)→Space n) (hg : ∀j,SliceGraph b (fun x u=>g x u j)) :
    Bank b (p+1) n where
  Param := I ⊕ Fin 2
  finite := inferInstance
  eval q := cutPlot (g (q ∘ Sum.inl)) (q (.inr 0)) (q (.inr 1))
  form := by
    intro j α U q v y hq hv hy
    apply hg j (fun i=>hq (.inl i)) _ hy
    exact putTerms (Ruled.add_term (hq (.inr 0)) (Ruled.mul_term (sub (hq (.inr 1)) (hq (.inr 0))) (hv 0))) (fun j=>hv j.succ)

theorem cut_member [Fintype I] (g : (I→ℝ)→Space (p+1)→Space n) (hg : ∀j,SliceGraph b (fun x u=>g x u j))
    (x : I→ℝ) (a d : ℝ) : cutPlot (g x) a d ∈ range (cutBank g hg).eval := by
  exact ⟨Sum.elim x ![a,d],rfl⟩

end EAC.ResultI.Count.HP.Uniform.AffineCuts14
