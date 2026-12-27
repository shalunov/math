import IU222OrbitTraces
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

/-- The column address may change with the generator. It must be
common to both samples. -/
def RisingRows (m : N M) (F : N M → Real M → Real M) :=
  ∀ a, a < m → ∀ j u, ∃ v, ∀ r,
    bit (F a r) (cp (ev j) u) = bit r (cp (ev (S j)) v)

def PairedBits (x r s : Real M) (h : N M) := ∀ j u,
  bx (bit r (cp (ev j) u)) (bit s (cp (ev j) u)) = bit x (plus h j)

theorem pairedBitsD (x : Real M) {r s : Γ → Real M} {h : Γ → N M}
    (a : RV A r) (b : RV A s) (c : Num A h) :
    D A (fun t => PairedBits x (r t) (s t) (h t)) := by
  let j := (Num.norm (V.last A)).up
  let u := Num.norm (V.last A.up)
  let p := (j.add j).cp u
  exact D.allN (D.allN (((bitD a.up.up p).bx (bitD b.up.up p)).eq
    (bitD (RV.const x) (c.up.up.add j))))

theorem paired_start (x r : Real M) : PairedBits x r (addBits r (payload x)) 0 := by
  intro j u; rw [zp]; exact read_difference r x j u

theorem paired_step (f : RisingRows m F) (v : a < m) (p : PairedBits x r s h) :
    PairedBits x (F a r) (F a s) (S h) := by
  intro j u
  obtain ⟨t,l⟩ := f a v j u
  rw [l,l,p,ps,sp]

theorem paired_trace (f : Signals M F) (v : RisingRows m F) (x r : Real M)
    (e : Allowed m w h) :
    PairedBits x (follow F w h r) (follow F w h (addBits r (payload x))) h := by
  refine D.ind (r:=fun t => Allowed m w t →
    PairedBits x (follow F w t r) (follow F w t (addBits r (payload x))) t) ?_ ?_ ?_ h e
  · let i := Num.norm (V.root M)
    exact (allowedD m w i).imp (pairedBitsD x
      (followD f (Num.const _) i (RV.const _)) (followD f (Num.const _) i (RV.const _)) i)
  · intro _
    rw [follow_zero f,follow_zero f]; exact paired_start _ _
  intro i l a
  rw [follow_s f,follow_s f]
  exact paired_step v (a _ (next _)) (l a.prev)

theorem PairedBits.root (p : PairedBits x r s h) :
    bx (bit r 0) (bit s 0) = bit x h := by
  have g := p 0 0
  rwa [ev0,cp,p0,p0,t0,p0] at g

theorem ticket_bit (G : M.obj) (T : N M → Real M → N M)
    (D₀ : N M → N M → Real M → N M → N M) (i : N M) (r : Real M) :
    lo (ticket G T D₀ i r) = bit r 0 := lo_cp _ _

theorem paired_ticket (f : Signals M F) (v : RisingRows m F)
    (G : M.obj) (T : N M → Real M → N M) (D₀ : N M → N M → Real M → N M → N M)
    (x r : Real M) (e : Allowed m w h) (i j : N M) :
    bx (lo (ticket G T D₀ i (follow F w h r)))
      (lo (ticket G T D₀ j (follow F w h (addBits r (payload x))))) = bit x h := by
  rw [ticket_bit,ticket_bit]; exact (paired_trace f v x r e).root

end IU222FO.Decode
