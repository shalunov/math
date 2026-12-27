import IU222VoteSupply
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

def Accepts (G : M.obj) (U : N M → Real M → N M) (B l : N M)
    (r s : Real M) (i j n v : N M) :=
  ∃ z, FitsPair G U r s i j z ∧ Supported B l v n z

theorem acceptsD (G : M.obj) (u : Indices M U) (B l : N M)
    {r s : Γ → Real M} {i j n v : Γ → N M} (a : RV A r) (b : RV A s)
    (d : Num A i) (g : Num A j) (t : Num A n) (y : Num A v) :
    D A (fun x => Accepts G U B l (r x) (s x) (i x) (j x) (n x) (v x)) := by
  let z := Num.norm (V.last A)
  let c := Num.norm (V.last A.up)
  exact D.exN (((fitsD G u a.up d.up z.lo).and (fitsD G u b.up g.up z.hi)).and
    (D.exN ((z.up.lt c).and (((votesD B l c y.up.up t.up.up).look z.up).eq (Num.const _)))))

theorem alignedD (G : M.obj) (x E : Real M) (n : N M)
    {r s : Γ → Real M} {i j : Γ → N M} (a : RV A r) (b : RV A s)
    (d : Num A i) (g : Num A j) :
    D A (fun t => Aligned x E G n (r t) (s t) (i t) (j t)) :=
  (edgeD x E a b).and ((d.lt (Num.const n)).and ((g.lt (Num.const n)).and
    (((mateD G n a b d).eq g).and (((mateD G n b a g).eq d).and
      ((V.degree (repD G a d)).eq (V.degree (repD G b g)))))))

theorem frame_answer {T : N M → Real M → N M} {D₀ : N M → N M → Real M → N M → N M}
    (h : FitsPair G (ticket G T D₀) r s i j z) :
    answer z = bx (bit r 0) (bit s 0) := by
  rw [answer,h.1.1,h.2.1,hi_cp,hi_cp,ticket_bit,ticket_bit]

theorem offset_origin (h : N M) : offsetRow h 0 = ev h := by
  apply D.ind (r:=fun t => offsetRow t 0 = ev t) _ _ _ h
  · let i := Num.norm (V.root M)
    exact (offsetD i (Num.const _)).eq (i.add i)
  · rw [offset_zero,ev0]
  intro t e; rw [offset_s,e,rise_even]

theorem mask_bit (x r : Real M) (h : N M) :
    bx (bit r 0) (bit (addBits r (depthMask x h)) 0) = bit x h := by
  have z : lo (0 : N M) = 0 := by
    have v : cp (0 : N M) 0 = 0 := by rw [cp,p0,p0,t0]
    exact (congrArg lo v.symm).trans (lo_cp _ _)
  rw [← add_xor,bxc (bit r _) _,bxc (bit r _) _,bxlaw,bit_bool,depthMask_bit,z,offset_origin,ev,
    (join_spec _ _ _).1]

theorem accepts_zero (G : M.obj) (T : N M → Real M → N M)
    (D₀ : N M → N M → Real M → N M → N M) (B l : N M)
    (x r : Real M) (i j h v : N M) :
    Accepts G (ticket G T D₀) B l r (addBits r (depthMask x h)) i j 0 v ↔ v = bit x h := by
  constructor
  · rintro ⟨z,u,c,f,p⟩
    have e := (votes_zero _ _ _ _ _ f).mp p
    rwa [frame_answer u,mask_bit,eq_comm] at e
  intro a
  let s := addBits r (depthMask x h)
  let z := pairFrame G (ticket G T D₀) r s i j 0
  have g := pair_frame G (ticket G T D₀) r s i j 0
  refine ⟨z,g,S z,next _,(votes_zero _ _ _ _ _ (next _)).mpr ?_⟩
  exact (frame_answer g).trans ((mask_bit _ _ _).trans a.symm)

end IU222FO.Decode
