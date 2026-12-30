import IU13BMountPolicyCodeLocalCodes
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

variable {Signed Lq v : M.obj}

variable {i₀ α₀ K₀ R' Y' j₀ E' F' H' l₀ r' : M.obj}

variable {ρ i' a'₀ r₀ f₀ t₀ T' G' Y₀ U' j' : M.obj}

variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}
variable (reg : Regional M δ W (M.app Tower θ) P d ρ f)

theorem ordered_parts (tr : M.isTrans X) (xy : M.mem (M.ordered x y) X) :
    M.mem x X ∧ M.mem y X := by
  have p := tr _ xy (M.pair x y) ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨tr _ p _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    tr _ p _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

include reg in
theorem Regional.names (mn : M.mem m a₁.names) (mr : M.mem m (M.app W ρ)) :
    M.mem m (M.app f a₁.names) := by
  obtain ⟨n,D,nw,mm,domain⟩ := (a₁.finite _).mp mn
  have dw : M.sub D M.omega := by
    intro i id
    obtain ⟨l,_,p⟩ := domain _ id
    exact (pair_domain a₁.addr.enc p).2
  have dd := reg.inc.1.1.1 _ reg.small _ reg.past
  obtain ⟨W',lev⟩ := reg.lev.restrict reg.inc.1.1 dd
  have top := reg.lev.agree lev reg.inc.1.1 (below_top dd) (at_top _ _)
  have vd : M.mem (M.app W d) (M.app W δ) :=
    (reg.lev.2 _ (at_top _ _) _).mpr ⟨d,dd,fun _ b => b⟩
  have low : M.mem D (M.app W d) := by
    rw [top]
    exact Rule5.rank_subset_mem lev (Rule5.rank_omega_mem reg.strong lev) dw
  have du := (reg.lev.trans reg.inc.1.1 (at_top _ _)) _ vd _ low
  obtain ⟨S,space⟩ := M.map_space D (M.app W d)
  have su := Rule5.Labels.space_rank reg.inc reg.lev du vd space
  have small := reg.lev.mono reg.inc.1.1 (at_top _ _) dd
  have sub : M.sub S a₁.names := by
    intro g gs
    have gm := (space g).mp gs
    exact (a₁.finite _).mpr ⟨n,D,nw,⟨gm.1,fun _ h =>
      ⟨small _ (gm.2 _ h).1,(gm.2 _ h).2⟩⟩,domain⟩
  have inX := reg.src.trans _ reg.rank
  have ir := (reg.arrow.sub_iff reg.src.trans reg.trans (inX _ su)
    (reg.inside a₁ a₁.names_low)).mpr sub
  apply ir
  apply (elementary_full_function_space reg.arrow reg.src.trans reg.trans (inX _ du)
    (inX _ vd) (inX _ su) space m (reg.covered _ mr)).mpr
  rw [reg.fixed _ low]
  refine ⟨mm.1,?_⟩
  intro i id
  have tr := reg.lev.trans reg.inc.1.1 (below_top reg.small)
  have mp := (mm.2 _ id).2
  exact ⟨reg.large _ (ordered_parts tr (tr _ mr _ mp)).2,mp⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
