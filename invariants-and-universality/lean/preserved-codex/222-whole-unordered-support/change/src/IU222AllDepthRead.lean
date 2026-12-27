import IU222TicketSquare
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

def PathRead (x E : Real M) (G : M.obj) (n m : N M)
    (U : N M → Real M → N M) (B : N M) (W : Real M) (k : N M) (r : Real M) :=
  MaskFailure G x (payload x) n r ∧
  ∀ i, i < n →
    let s := addBits r (payload x)
    let j := mate G n r s i
    Aligned x E G n r s i j ∧
    ∀ w h, Allowed m w h →
      let u := follow shifts w h r
      let v := follow shifts w h s
      let c := MovingLabel G n shifts w i r h
      let d := MovingLabel G n shifts w j s h
      v = addBits u (depthMask x h) ∧
      Aligned x E G n u v c d ∧
      bx (lo (U c u)) (lo (U d v)) = bit x h ∧
      (¬ Avoid x W k h u → ∀ a, a < m →
        let u' := shifts a u
        let v' := shifts a v
        let c' := mate G n u u' c
        let d' := mate G n v v' d
        v' = addBits u' (depthMask x (S h)) ∧
        Aligned x E G n u' v' c' d' ∧
        Aligned x E G n u u' c c' ∧ Aligned x E G n v v' d d' ∧
        ExactStep G U B a u u' c c' ∧ ExactStep G U B a v v' d d')

theorem read_paths (o : Obstruction x n G C E) (z : Regular G x E n r)
    {W : Real M} {k : N M}
    (l : ∀ h r, ¬Avoid x W k h r → VerifiedPair x E G n m (ticket G T D₀) B h r) :
    PathRead x E G n m (ticket G T D₀) B W k r := by
  obtain ⟨e,_,b⟩ := payload_edge z
  refine ⟨b,?_⟩
  intro i g s j
  refine ⟨initial_pair o e g,?_⟩
  intro w h y u v c d
  obtain ⟨p,q⟩ := masked_trace o shiftsD (shift_family x m) (shift_rises m) z g y
  have t : v = addBits u (depthMask x h) := path_mask x r w h
  refine ⟨t,p,by rw [ticket_bit,ticket_bit]; exact q,?_⟩
  intro no a ha
  have V := l h u no
  have V' : Verified x E G n m shifts (ticket G T D₀) B v := t.symm ▸ V.2
  exact ⟨by rw [t]; exact shift_mask _ _ _ _,step_read o p V.1 V' ha⟩

/-- Both roots use the same fixed table, and the same signed family
at every horizon. The local readout is guarded at the current node,
not asserted to succeed everywhere on the tree. -/
theorem all_depth_read (ad : AD M) (o : Obstruction x n G C E) (t : Indices M T)
    (d : PredictorD M D₀) (p : AE M (Revealed G n T D₀)) (m k : N M) :
    ∃ B W, Bound W (S k) ∧ ChoiceDef M (Avoid x W k) ∧
      (∀ h, Thin (Avoid x W k h) k) ∧ AE M (PathRead x E G n m (ticket G T D₀) B W k) := by
  obtain ⟨B,W,y,l⟩ := fixed_table ad o t d p m k
  exact ⟨B,W,y,avoidD _ _ _,fun h => (l h).1,
    (regular_ae ad o).imp fun _ z => read_paths o z (fun h => (l h).2)⟩

end IU222FO.Decode
