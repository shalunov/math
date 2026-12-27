import IU222CertifiedVote
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


open IU225.PackedProgram IU225.FiniteCert
set_option maxHeartbeats 16000000
variable {o : Fn M} {G : M.obj} {U : N M → Real M → N M} {r s : Real M}
    {B a z y c i j l b v : N M}

variable {x W E C : Real M} {h n d k : N M}

def ValidAt (x W E : Real M) (k l : N M) (G : M.obj) (n B : N M)
    (U : N M → Real M → N M) (d : N M) :=
  ∀ h r i j v, Survives x W k l h r →
    Aligned x E G n r (addBits r (depthMask x h)) i j →
    (Accepts G U B l r (addBits r (depthMask x h)) i j d v ↔ v = bit x (plus h d))

theorem validAtD (x W E : Real M) (k l : N M) (G : M.obj) (n B : N M)
    (u : Indices M U) : LocalPred M (ValidAt x W E k l G n B U) := by
  intro Γ A d t
  apply D.allN; apply allR; apply D.allN; apply D.allN; apply D.allN
  let h := (Num.norm (V.last A)).up.up.up.up
  let r := (RV.view (V.last A.up)).up.up.up
  let s := addD r (depthMaskD x h)
  let i := (Num.norm (V.last A.up.up)).up.up
  let j := (Num.norm (V.last A.up.up.up)).up
  let v := Num.norm (V.last A.up.up.up.up)
  let q := t.up.up.up.up.up
  exact (survivesD x W k l h r).imp ((alignedD G x E n r s i j).imp
    ((acceptsD G u B l r s i j q v).iff (v.eq (bitD (RV.const x) (h.add q)))))

theorem lower_vote (o : Obstruction x n G C E)
    (f : ValidAt x W E k l G n B U d)
    (y : Survives x W k l h r)
    (g : Aligned x E G n r (addBits r (depthMask x h)) i j)
    (p : VerifiedPair x E G n (twice l) U B h r)
    (t : Accepts G U B l r (addBits r (depthMask x h)) i j (S d) v) :
    v = bit x (plus h (S d)) := by
  obtain ⟨z,u,c,b,w⟩ := t
  obtain ⟨m,_,a,q⟩ := (votes_s _ _ _ _ _ _ b).mp w
  have D₁ : Region M (fun s => ¬Survives x W k l (S h) s) :=
    fun s => (survivesD _ _ _ _ (Num.const _) s).neg
  obtain ⟨j₀,j₁,j₂⟩ := votes_meet (P:=fun s => ¬Survives x W k l (S h) s)
    D₁ (durable_children y) a
  obtain ⟨w,t,v₀,L,R⟩ := q _ j₁
  have s := step_read o g p.1 p.2 (a _ j₁).1
  have e := s.1
  have b₀ := hop_sound s.2.2.2.1 u.1 L
  have b₁ := hop_sound s.2.2.2.2 u.2 R
  rw [shift_mask] at e b₁
  rw [ps,← sp]
  exact (f _ _ _ _ _ (not_not.mp j₂) e).mp ⟨w,⟨b₀,b₁⟩,c,t,v₀⟩

theorem raise_vote (o : Obstruction x n G C E) (u : Indices M U)
    (f : ValidAt x W E k l G n B U d)
    (y : Survives x W k l h r)
    (g : Aligned x E G n r (addBits r (depthMask x h)) i j)
    (p : VerifiedPair x E G n (twice l) U B h r)
    (e : v = bit x (plus h (S d))) :
    Accepts G U B l r (addBits r (depthMask x h)) i j (S d) v := by
  have D₁ : Region M (fun s => ¬Survives x W k l (S h) s) :=
    fun s => (survivesD _ _ _ _ (Num.const _) s).neg
  obtain ⟨m,a,q⟩ := votes_exist (P:=fun s => ¬Survives x W k l (S h) s)
    D₁ (durable_children y)
  apply vote_supply u a
  intro j₀ j₁
  have s := step_read o g p.1 p.2 (a j₀ j₁).1
  have g₀ := s.1
  rw [shift_mask] at g₀
  rw [ps,← sp] at e
  obtain ⟨w,b,t⟩ := (f _ _ _ _ _ (not_not.mp (q _ j₁)) g₀).mpr e
  apply from_child s.2.2.2.1 s.2.2.2.2 _ t
  rwa [shift_mask]

theorem durable_vote {T : N M → Real M → N M} {D₀ : N M → N M → Real M → N M → N M}
    (o : Obstruction x n G C E) (t : Indices M T) (u : PredictorD M D₀)
    (p : ∀ h r, ¬Avoid x W (S k) h r → VerifiedPair x E G n (twice l) (ticket G T D₀) B h r) :
    ∀ d, ValidAt x W E k l G n B (ticket G T D₀) d := by
  apply D.ind (validAtD x W E k l G n B (ticketD G t u) (Num.norm (V.root M)))
  · intro h r i j v _ _
    rw [p0]; exact accepts_zero _ _ _ _ _ _ _ _ _ _ _
  intro d f h r i j v y g
  have a := p h r (survives_now y)
  exact ⟨lower_vote o f y g a,raise_vote o (ticketD G t u) f y g a⟩

end IU222FO.Decode
