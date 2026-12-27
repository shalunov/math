import IU222VoteMonotone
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

def HasChild (B l v n c z a : N M) :=
  ∃ y, y < c ∧ look (votesAt B l c v n) y = 0 ∧
    PacketHop B a c (lo z) (lo y) ∧ PacketHop B a c (hi z) (hi y)

theorem hasChildD (B l : N M) {v n c z a : Γ → N M} (h : Num A v) (k : Num A n)
    (d : Num A c) (p : Num A z) (u : Num A a) :
    D A (fun t => HasChild B l (v t) (n t) (c t) (z t) (a t)) := by
  let y := Num.norm (V.last A)
  exact D.exN ((y.lt d.up).and ((((votesD B l d h k).up.look y).eq (Num.const _)).and
    ((hopD B u.up d.up p.up.lo y.lo).and (hopD B u.up d.up p.up.hi y.hi))))

def ReadyVote (G : M.obj) (U : N M → Real M → N M) (B l v n : N M)
    (r s : Real M) (i j a m : N M) :=
  ∀ t, m ≤ t → ∀ c, m ≤ c → HasChild B l v n c (pairFrame G U r s i j t) a

theorem readyD (G : M.obj) (u : Indices M U) (B l v n : N M) (r s : Real M) (i j : N M) :
    SeqDef M (ReadyVote G U B l v n r s i j) := by
  intro Γ A a m p d
  let t := (Num.norm (V.last A)).up
  let c := Num.norm (V.last A.up)
  exact D.allN ((d.up.le (Num.norm (V.last A))).imp (D.allN ((d.up.up.le c).imp
    (hasChildD B l (Num.const _) (Num.const _) c
      (pairFrameD G u (RV.const _) (RV.const _) (Num.const _) (Num.const _) t) p.up.up))))

theorem from_child {n i' j' : N M} {r' s' : Real M}
    (e : ExactStep G U B a r r' i i') (f : ExactStep G U B a s s' j j')
    (u : FitsPair G U r' s' i' j' y) (p : Supported B l v n y) :
    ∃ m, ReadyVote G U B l v n r s i j a m := by
  obtain ⟨b,h,z⟩ := p
  obtain ⟨m,d⟩ := hop_supply e u.1
  obtain ⟨k,g⟩ := hop_supply f u.2
  refine ⟨plus b (plus m k),fun t y₀ c v₀ => ?_⟩
  have a := ll (leP _ _) v₀
  refine ⟨y,tll h a,votes_larger _ _ _ _ a _ h z,?_⟩
  rw [pairFrame,lo_cp,hi_cp]
  exact ⟨d t (ll (leP _ _) (ll (leQ _ _) y₀)) c (ll (leP _ _) (ll (leQ _ _) v₀)),
    g t (ll (leQ _ _) (ll (leQ _ _) y₀)) c (ll (leQ _ _) (ll (leQ _ _) v₀))⟩

theorem vote_supply {n t : N M} (u : Indices M U)
    (q : DistinctVotes l t)
    (e : ∀ p, p < S l → ∃ m, ReadyVote G U B l v n r s i j (look t p) m) :
    ∃ z, FitsPair G U r s i j z ∧ Supported B l v (S n) z := by
  let H := fun p => ReadyVote G U B l v n r s i j (look t p)
  have g : SeqDef M H :=
    fun a b => readyD G u B l v n r s i j ((Num.const _).look a) b
  have w : ∀ i b c, b ≤ c → H i b → H i c :=
    fun _ _ _ k p m d j a => p m (ll k d) j (ll k a)
  obtain ⟨m,h⟩ := finite_ceiling g w (S l) e
  let z := pairFrame G U r s i j m
  let c := S (plus z (plus t m))
  have l₀ : z < c := ltS.mpr (leP _ _)
  refine ⟨z,pair_frame _ _ _ _ _ _ _,c,l₀,(votes_s _ _ _ _ _ _ l₀).mpr
    ⟨t,ltS.mpr (ll (leP _ _) (leQ _ _)),q,fun p a => ?_⟩⟩
  exact h p a m (refl _) c (ll (leQ _ _) (ll (leQ _ _) (.inr (next _))))

end IU222FO.Decode
