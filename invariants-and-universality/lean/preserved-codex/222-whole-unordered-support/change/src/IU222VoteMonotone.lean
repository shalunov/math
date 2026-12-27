import IU222VoteMachine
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

theorem votesD (B l : N M) {c v n : Γ → N M} (h : Num A c)
    (t : Num A v) (w : Num A n) :
    Num A (fun s => votesAt B l (c s) (v s) (n s)) := by
  have g := (FnV.fixed (votes_comp (o:=fun _ => 0) B l Computes.ident.left
    Computes.ident.right.left Computes.ident.right.right).1).call (h.cp (t.cp w))
  simpa only [lo_cp,hi_cp] using g

theorem hopD (B : N M) {a c z y : Γ → N M} (h : Num A a) (t : Num A c)
    (w : Num A z) (b : Num A y) :
    D A (fun s => PacketHop B (a s) (c s) (z s) (y s)) := by
  have g := tests_definable (hop_test (o:=fun _ => 0) (Computes.kon B) Computes.ident.left.left
    Computes.ident.left.right Computes.ident.right.left Computes.ident.right.right)
    ((h.cp t).cp (w.cp b))
  simpa only [lo_cp,hi_cp] using g

theorem votes_larger {d : N M} (B l v n : N M) (e : c ≤ d) :
    ∀ z, z < c → look (votesAt B l c v n) z = 0 → look (votesAt B l d v n) z = 0 := by
  apply D.ind (r:=fun n => ∀ z, z < c → look (votesAt B l c v n) z = 0 →
      look (votesAt B l d v n) z = 0) _ _ _ n
  · let h := (Num.norm (V.root M)).up
    let z := Num.norm (V.last (base M))
    exact D.allN ((z.lt (Num.const _)).imp
      ((((votesD B l (Num.const _) (Num.const _) h).look z).eq (Num.const _)).imp
        (((votesD B l (Num.const _) (Num.const _) h).look z).eq (Num.const _))))
  · intro z h a
    exact (votes_zero _ _ _ _ _ (tll h e)).mpr ((votes_zero _ _ _ _ _ h).mp a)
  intro n p z h a
  obtain ⟨t,j,g,q⟩ := (votes_s _ _ _ _ _ _ h).mp a
  refine (votes_s _ _ _ _ _ _ (tll h e)).mpr ⟨t,tll j e,g,fun i y => ?_⟩
  obtain ⟨u,b,f,m,s⟩ := q i y
  exact ⟨u,tll b e,p u b f,hop_larger e m,hop_larger e s⟩

def Supported (B l v n z : N M) :=
  ∃ c, z < c ∧ look (votesAt B l c v n) z = 0

def FitsPair (G : M.obj) (U : N M → Real M → N M) (r s : Real M) (i j z : N M) :=
  Fits G U r i (lo z) ∧ Fits G U s j (hi z)

def pairFrame (G : M.obj) (U : N M → Real M → N M) (r s : Real M) (i j m : N M) :=
  cp (packet G U r i m) (packet G U s j m)

theorem pairFrameD (G : M.obj) (u : Indices M U) {r s : Γ → Real M} {i j m : Γ → N M}
    (a : RV A r) (b : RV A s) (v : Num A i) (g : Num A j) (h : Num A m) :
    Num A (fun t => pairFrame G U (r t) (s t) (i t) (j t) (m t)) :=
  (packetD G u a v h).cp (packetD G u b g h)

theorem pair_frame (G : M.obj) (U : N M → Real M → N M) (r s : Real M) (i j m : N M) :
    FitsPair G U r s i j (pairFrame G U r s i j m) := by
  rw [FitsPair,pairFrame,lo_cp,hi_cp]
  exact ⟨packet_fits _ _ _ _ _,packet_fits _ _ _ _ _⟩

end IU222FO.Decode
