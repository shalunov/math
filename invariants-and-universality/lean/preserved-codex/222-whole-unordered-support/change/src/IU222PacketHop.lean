import IU222PrefixVerifier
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

def ask (B a z : N M) := command B (lo (lo z)) a (hi (lo z))
def need (q : N M) := lo (look (lo q) (lo (hi q)))

def PacketHop (B a c z y : N M) :=
  let q := ask B a z
  let d := dispatch (unword (hi z)) q
  need q ≤ lo (hi z) ∧ lo d = lo y ∧
    ∀ i, i < lo (hi y) → ∃ w, w < c ∧ lo w ≤ lo (hi z) ∧
      Checks (bit (unword (hi z))) (hi d) i (bit (unword (hi y)) i) w

theorem hop_test {B a c z y : Fn M} (h : Computes o B) (l : Computes o a)
    (u : Computes o c) (v : Computes o z) (m : Computes o y) :
    Tests o (fun t => PacketHop (B t) (a t) (c t) (z t) (y t)) := by
  have p : Computes o (fun t => ask (B t) (a t) (z t)) :=
    h.pair ((v.left.left.pair l).pair v.left.right)
  have f := pref_dispatch v.right p
  unfold PacketHop
  apply Tests.and (Tests.le (p.left.look p.right.left).left v.right.left)
  apply Tests.and (Tests.eq f.left m.left)
  apply Tests.allBelow _ m.right.left
  apply tests_exists _ (u.ap Computes.ident.left)
  apply Tests.and (Tests.le Computes.ident.right.left
    (v.right.left.ap Computes.ident.left.left))
  exact pref_checks (v.right.ap Computes.ident.left.left) (f.right.ap Computes.ident.left.left)
    Computes.ident.left.right (word_program (m.right.ap Computes.ident.left.left)
      Computes.ident.left.right) Computes.ident.right

def Fits (G : M.obj) (U : N M → Real M → N M) (r : Real M) (i z : N M) :=
  lo z = cp i (U i r) ∧ Agree (unword (hi z)) (rep G r i) (lo (hi z))

theorem fitsD (G : M.obj) (t : Indices M U) {r : Γ → Real M} {i z : Γ → N M}
    (h : RV A r) (l : Num A i) (v : Num A z) : D A (fun x => Fits G U (r x) (i x) (z x)) :=
  (v.lo.eq (l.cp (t l h))).and (agreeD (unwordD v.hi) (repD G h l) v.hi.lo)

theorem packet_local {q : N M} (u : Agree r s (need q)) : dispatch r q = dispatch s q := by
  have d : Agree (join r (tag (hi (hi q)))) (join s (tag (hi (hi q)))) (need q) := by
    intro z l
    rcases parity z with ⟨i,e|e⟩
    · rw [e] at l ⊢
      unfold ev at *
      rw [(join_spec _ _ _).1,(join_spec _ _ _).1]; exact u i (llt (leP i i) l)
    rw [e]; unfold ev
    rw [(join_spec _ _ _).2,(join_spec _ _ _).2]
  exact congrArg (look _) (cyl_eq d)

theorem hop_sound (e : ExactStep G U B a r s i j) (f : Fits G U r i z)
    (p : PacketHop B a c z y) : Fits G U s j y := by
  have h : ask B a z = command B i a (U i r) := by rw [ask,f.1,lo_cp,hi_cp]
  dsimp only [PacketHop] at p
  rw [packet_local (f.2.mono p.1),h] at p
  refine ⟨?_,fun k v => ?_⟩
  · rw [← p.2.1,← IU223FO.Path.unpair_all (lo (dispatch (rep G r i) (command B i a (U i r)))),
      e.1,e.2.1]
  obtain ⟨w,_,l,t⟩ := p.2.2 k v
  apply (e.2.2 k _).mp
  refine ⟨w,?_⟩
  simp only [Query,lo_cp,hi_cp]
  exact checks_prefix (f.2.mono l) t

theorem hop_larger {d : N M} (e : c ≤ d) (v : PacketHop B a c z y) : PacketHop B a d z y := by
  refine ⟨v.1,v.2.1,fun i u => ?_⟩
  obtain ⟨w,p,g⟩ := v.2.2 i u
  exact ⟨w,tll p e,g⟩

end IU222FO.Decode
