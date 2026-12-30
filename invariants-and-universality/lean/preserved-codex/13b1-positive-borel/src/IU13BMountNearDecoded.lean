import IU13BMountWidthFixed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near.Branch

def Decoded (N : ZFCModel.{0}) (Ω Pow Raw Enc Pool Codes : N.obj) :=
  ∀ p, N.mem p Codes → ∃ c, N.mem c Raw ∧ ∃ m, p = N.ordered c m ∧
    ∃ n, N.mem n Ω ∧ ∃ D, N.mem D Pow ∧ N.Map m D Pool ∧
    ∀ i, N.mem i D → ∃ l, N.mem l n ∧ N.atPair Enc l i

theorem decoded_code (Ω Pow Raw Enc Pool Codes : Nat) :
    Scope.codesIn (fun N _ r => Decoded N (r Ω) (r Pow) (r Raw) (r Enc) (r Pool) (r Codes)) := by
  refine Scope.ciChange (Scope.ciBall Codes (Scope.ciBex (Raw+1) (Scope.ciSome (Scope.ciAnd (Scope.ciOrdered 2 1 0)
    (Scope.ciBex (Ω+3) (Scope.ciBex (Pow+4) (Scope.ciAnd (Scope.ciMap 2 0 (Pool+5))
    (Scope.ciBall 0 (Scope.ciBex 2 (Scope.ciEntry (Enc+7) 0 1)))))))))) ?_
  intro N U tr r mem
  constructor
  · intro h p pc
    obtain ⟨c,cr,m,_,rest⟩ := h _ pc
    exact ⟨c,cr,m,rest⟩
  intro h p pc
  obtain ⟨c,cr,m,rfl,rest⟩ := h _ pc
  exact ⟨c,cr,m,(ordered_parts tr (tr _ (mem Codes) _ pc)).2,rfl,rest⟩

theorem lift_decoded {Ω Pow Raw Enc Pool Codes : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Ω X) (h1 : M.mem Pow X) (h2 : M.mem Raw X) (h3 : M.mem Enc X) (h4 : M.mem Pool X) (h5 : M.mem Codes X)
    (law : Decoded M Ω Pow Raw Enc Pool Codes) :
    Decoded M (M.app f Ω) (M.app f Pow) (M.app f Raw) (M.app f Enc) (M.app f Pool) (M.app f Codes) := by
  let row : Nat → M.obj := push Ω (push Pow (push Raw (push Enc (push Pool (fun _ => Codes)))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (fun _ => h5)))))
  exact (transport_local (decoded_code 0 1 2 3 4 5) el tx tp 5 row h5 (fun i _ => valid i)).mp law

theorem decoder (a₀ : Materials M δ W θ Tower νL Pool Par) :
    Decoded M M.omega (M.power M.omega) a₀.rawStock a₀.enc Pool a₀.codes := by
  intro p pc
  obtain ⟨c,m,cr,mn,eq⟩ := (a₀.prod _).mp pc
  obtain ⟨n,D,nw,mm,read⟩ := (a₀.finite _).mp mn
  refine ⟨c,cr,m,eq,n,nw,D,(M.laws.power_spec _ _).mpr ?_,mm,read⟩
  intro i id
  obtain ⟨l,_,ll⟩ := read _ id
  exact (pair_domain a₀.addr.enc ll).2

theorem Decoded.subset (a₀ : Materials M δ W θ Tower νL Pool Par)
    (dec : Decoded M M.omega (M.power M.omega) a₀.rawStock a₀.enc U C) (sub : M.sub U Pool) :
    M.sub C a₀.codes := by
  intro p pc
  obtain ⟨c,cr,m,eq,n,nw,D,_,mm,read⟩ := dec _ pc
  exact (a₀.prod _).mpr ⟨c,m,cr,(a₀.finite _).mpr ⟨n,D,nw,
    ⟨mm.1,fun _ h => ⟨sub _ (mm.2 _ h).1,(mm.2 _ h).2⟩⟩,read⟩,eq⟩

end Near.Branch
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
