import SharedAxes1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
variable {n S₀ F₀ f g a b i j : S.{u}} {k : ℕ} {p : Fin k ≃ I}
variable {N₀ : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {ord W r Z τ T table F h : S.{u}}
  {D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ)}

/-- Local transport retains the actual site/face embeddings and the old
bank. The arity is arbitrary, but none of these old axes are collected. -/
theorem transportAt [Fintype I] (c : Frame V m) (ac : InternalChoice V)
    (down : ∀ n ∈ segment M ℵ₀, Normalize.sub n (segment M ℵ₀))
    (ht : segment M θ ∈ V) (hq : segment M (2 ^ κ) ∈ V)
    (e : n.Equiv (N₀.tick k)) (hj : J ∈ segment M (2 ^ κ)) (d : DomainsIn V θ v)
    (hr : v.reals = Rl) (s : Slots V M X) (sl : Slice V n (segment M θ) S₀ F₀)
    (D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ))
    (H : Hosts V) (code : ResultCode M V κ Rl) (p : Fin k ≃ I) :
    ∃ f g, Square V M X n (segment M θ) S₀ F₀ N₀ p f g ∧
      ∃ W table, H.Miss code (orderKeys M p) v J W table ∧
      ∃ T ∈ V, Missed H code N₀ n (segment M θ) S₀ F₀ J T ∧
        ∃ y ∈ Rl, Graph S₀ Rl T (Padded (axisSet M (sites X)) f table y) := by
  have j := c.down hq hj
  obtain ⟨cols⟩ := makeColumns c ac ht s d
  obtain ⟨f,sm⟩ := makeSiteMap c code.omega ht down e d sl cols p
  obtain ⟨g,sq⟩ := makeSquare c code.omega ht down e d s sl sm
  obtain ⟨ord,q⟩ := originalOrder c code.omega down p d e
  obtain ⟨Z,τ,a,_⟩ := arguments c D₀ q code.omega d.positions code.kappa d.args d.exact.arguments
  obtain ⟨_,ans⟩ := boundedAnswers c down D₀ H code N₀ d.positions j
  obtain ⟨W,table,miss⟩ := H.omitBank code c (orderIn p d c) d hr hq hj
  have ag := bankAgreement c down j d.positions q a miss.bank ans
  exact ⟨f,g,sq,W,table,miss,canonical_missed_table_at c down e j d hr sl sq ag miss⟩

theorem everyArity (c : Frame V m) (wr : WeightResult M V κ θ) (all : SharedAxes M V κ θ)
    (D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ))
    (H : Hosts V) (code : ResultCode M V κ Rl) (N₀ : Clock (segment M ℵ₀))
    (hj : J ∈ segment M (2 ^ κ)) (hn : n ∈ segment M ℵ₀) (large : N₀.tick 1 ∈ n)
    (sl : Slice V n (segment M θ) S₀ F₀) :
    ∃ T ∈ V, Missed H code N₀ n (segment M θ) S₀ F₀ J T := by
  have r := wr.prior.prior.donor
  obtain ⟨k,e⟩ := N₀.enum n hn
  have hk : 2 ≤ k := (N₀.lt _ _).mp ((PSet.Mem.congr_right e).mp large)
  obtain ⟨I,hi,nt,X,v,card,_,hr,d,s⟩ := all Rl code k hk
  let p := (Fintype.equivFinOfCardEq card).symm
  obtain ⟨_,_,_,_,_,_,T,hT,u,_⟩ := transportAt c wr.choice (ordinalDown r.minimum.omega)
    (r.cardinals _ (by simp)) (r.cardinals _ (by simp)) e hj d hr s sl D₀ H code p
  exact ⟨T,hT,u⟩

end IU1795.Ordinary.Transport
end
