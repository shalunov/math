import IU222PacketHop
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

def packet (G : M.obj) (U : N M → Real M → N M) (r : Real M) (i m : N M) :=
  cp (cp i (U i r)) (Cyl (rep G r i) m)

theorem packetD (G : M.obj) (t : Indices M U) {r : Γ → Real M} {i m : Γ → N M}
    (h : RV A r) (l : Num A i) (v : Num A m) :
    Num A (fun x => packet G U (r x) (i x) (m x)) :=
  (l.cp (t l h)).cp (cylD (repD G h l) v)

theorem packet_size (G : M.obj) (U : N M → Real M → N M) (r : Real M) (i m : N M) :
    lo (hi (packet G U r i m)) = m := by rw [packet,hi_cp,Cyl,lo_tab]

theorem packet_fits (G : M.obj) (U : N M → Real M → N M) (r : Real M) (i m : N M) :
    Fits G U r i (packet G U r i m) := by
  rw [Fits,packet_size,packet,lo_cp,hi_cp]
  exact ⟨rfl,rev (agreeCyl (unword_cyl _))⟩

theorem hop_supply (e : ExactStep G U B a r s i j) (f : Fits G U s j y) :
    ∃ m, ∀ t, m ≤ t → ∀ c, m ≤ c → PacketHop B a c (packet G U r i t) y := by
  let q := command B i a (U i r)
  let d := dispatch (rep G r i) q
  let Q := fun k b => ∃ w, w < b ∧ Checks (bit (rep G r i)) (hi d) k (bit (rep G s j) k) w
  have l : SeqDef M Q := by
    intro Γ A k b h v
    let w := Num.norm (V.last A)
    exact D.exN ((w.lt v.up).and (checksD (RV.const _) (RV.const _) (Num.const _) h.up w))
  have up : ∀ k b c, b ≤ c → Q k b → Q k c := by
    rintro _ _ _ h ⟨w,a,z⟩; exact ⟨w,tll a h,z⟩
  have k (v : N M) (_ : v < lo (hi y)) : ∃ b, Q v b := by
    obtain ⟨w,p⟩ := (e.2.2 v _).mpr rfl
    simp only [Query,lo_cp,hi_cp] at p
    exact ⟨S w,w,next _,p⟩
  obtain ⟨m,h⟩ := finite_ceiling l up _ k
  refine ⟨plus (need q) m,fun t u c v => ?_⟩
  let z := packet G U r i t
  have p : ask B a z = q := by rw [ask,(packet_fits _ _ _ _ _).1,lo_cp,hi_cp]
  have g := (packet_fits G U r i t).2
  rw [packet_size] at g
  have s₀ := ll (leP _ _) u
  dsimp only [PacketHop]
  rw [p,packet_size,packet_local (g.mono s₀)]
  refine ⟨s₀,?_,fun b w => ?_⟩
  · rw [f.1,← IU223FO.Path.unpair_all (lo (dispatch (rep G r i) q))]
    unfold q; rw [e.1,e.2.1]
  obtain ⟨n,d,z⟩ := h b w
  have y := ll (low_index n) (ll (.inr d) (ll (leQ _ _) u))
  rw [f.2 _ w]
  exact ⟨n,tll d (ll (leQ _ _) v),y,checks_prefix (rev (g.mono y)) z⟩

end IU222FO.Decode
