import IU222MovingMask
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E r s : Real M} {P : Real M → Prop}
    {F : N M → Real M → Real M} {U T : N M → Real M → N M}
    {D₀ : N M → N M → Real M → N M → N M}
    {n m B w h a i j : N M}

def ExactStep (G : M.obj) (U : N M → Real M → N M) (B a : N M)
    (r s : Real M) (i j : N M) :=
  let q := command B i a (U i r)
  let c := dispatch (rep G r i) q
  lo (lo c) = j ∧ hi (lo c) = U j s ∧
  ∀ k v, (∃ w, Query (rep G r i) (cp q (cp k (cp v w)))) ↔ v = bit (rep G s j) k

def VerifiedPair (x E : Real M) (G : M.obj) (n m : N M)
    (U : N M → Real M → N M) (B h : N M) (r : Real M) :=
  Verified x E G n m shifts U B r ∧
    Verified x E G n m shifts U B (addBits r (depthMask x h))

def Avoid (x W : Real M) (k h : N M) (r : Real M) :=
  OpenAt W (S k) r ∨ OpenAt W (S k) (addBits r (depthMask x h))

theorem avoidD (x W : Real M) (k : N M) : ChoiceDef M (Avoid x W k) :=
  fun h r => (openR _ _ r).or (openR _ _ (addD r (depthMaskD x h)))

theorem avoid_thin (x : Real M) {W : Real M} {k : N M} (z : Bound W (S k)) (h : N M) :
    Thin (Avoid x W k h) k := by
  have u : Thin (OpenAt W (S k)) (S k) := ⟨W,z,fun _ => id⟩
  exact u.either (translate_thin u _)

/-- A single command table and a single open error code. Both are
chosen before the depth, the path, and both internal labels. -/
theorem fixed_table (ad : AD M) (z : Obstruction x n G C E)
    (t : Indices M T) (d : PredictorD M D₀) (p : AE M (Revealed G n T D₀)) (m k : N M) :
    ∃ B W, Bound W (S k) ∧ ∀ h, Thin (Avoid x W k h) k ∧
      ∀ r, ¬Avoid x W k h r → VerifiedPair x E G n m (ticket G T D₀) B h r := by
  obtain ⟨B,W,u,v⟩ := two_root_tables ad z t d p shiftsD (shift_family x m) (S k)
  have e (r) (g : ¬OpenAt W (S k) r) : Verified x E G n m shifts (ticket G T D₀) B r :=
    (not_not.mp (fun b => g (v r b))).2.2.1
  exact ⟨B,W,u,fun h => ⟨avoid_thin x u h,fun r a =>
    ⟨e r (fun b => a (.inl b)),e _ (fun b => a (.inr b))⟩⟩⟩

theorem step_read (o : Obstruction x n G C E)
    (z : Aligned x E G n r s i j) (p : Verified x E G n m shifts U B r)
    (q : Verified x E G n m shifts U B s) (l : a < m) :
    let r' := shifts a r
    let s' := shifts a s
    let i' := mate G n r r' i
    let j' := mate G n s s' j
    Aligned x E G n r' s' i' j' ∧
    Aligned x E G n r r' i i' ∧ Aligned x E G n s s' j j' ∧
    ExactStep G U B a r r' i i' ∧ ExactStep G U B a s s' j j' := by
  have e := (p.2 _ z.2.1).2 a l
  have v := (q.2 _ z.2.2.1).2 a l
  exact ⟨align_square o z e.1 v.1,initial_pair o e.1 z.2.1,initial_pair o v.1 z.2.2.1,
    e.2.2.2,v.2.2.2⟩

end IU222FO.Decode
