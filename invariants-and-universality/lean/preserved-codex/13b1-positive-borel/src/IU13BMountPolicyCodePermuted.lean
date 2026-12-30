import IU13BMountPolicyCodeReadCertified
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

variable {μ f' z₀ P' : M.obj}

variable {r₁ : GStarRound M}

def Permuted (a₀ : Materials M δ W θ Tower νL Pool Par)
    (k w β a η α τ B args σ f : M.obj) :=
  let n := M.succ (M.succ k)
  M.mem η β ∧ M.mem δ η ∧ M.mem α δ ∧ Inaccessible M α ∧ M.mem τ α ∧
  w = Rule5.token M τ (M.succ k) B ∧ M.Map args n (M.app Tower η) ∧ Perm M n σ ∧
  (∀ i, M.mem i (M.succ k) → M.app args i = M.app a i) ∧
  (∀ i, M.mem i n → M.app f i = M.app args (M.app σ i)) ∧ FixedRow a₀ η α τ n f B

theorem rank_succ_le (o : M.Ordinal θ) (lt : M.mem t θ) : M.mem (M.succ t) (M.succ θ) := by
  have s : M.sub (M.succ t) θ := fun _ h =>
    ((M.mem_succ _ _).mp h).elim (fun m => o.1 _ lt _ m) (fun e => e.symm ▸ lt)
  have ord : M.Ordinal (M.succ t) := by
    refine ⟨?_,fun _ h => o.2.1 _ (s _ h),fun _ _ a b => o.2.2 _ _ (s _ a) (s _ b)⟩
    intro i hi j hj
    rcases (M.mem_succ _ _).mp hi with it|rfl
    · exact below_top (o.2.1 _ lt _ it _ hj)
    exact below_top hj
  apply (M.mem_succ _ _).mpr
  rcases ord_compare ord o with h|h
  · exact .inr (M.laws.ext _ _ fun _ => ⟨s _,h _⟩)
  exact .inl h

theorem Permuted.realizes (entry : Permuted a₀ k w β a t α τ B A s f)
    (bt : M.mem β (M.succ θ)) (kw : M.mem k M.omega) (wt : M.mem w e.atoms.types) :
    RealizedBelow e k w β a := by
  obtain ⟨tb,dt,ad,ia,ta,eq,am,pm,front,order,cert⟩ := entry
  have ht := below_le a₀.ord bt tb
  have ht' : M.mem (M.succ t) (M.succ θ) := rank_succ_le a₀.ord ht
  have sw := M.laws.infinity.1.2 _ kw
  obtain ⟨fm,C,lang,truth⟩ := cert.read ht' dt ad ia ta (M.laws.infinity.1.2 _ sw)
  have sub : M.sub B a₀.codes := fun _ b => ((lang _).mp ((truth _).mp b).1).1.1
  have td := a₀.inc.1.1.1 _ ad _ ta
  obtain ⟨_,dom,ar,pay⟩ := e.tokens _ _ _ td sw sub (eq ▸ e.sub _ wt)
  rw [←eq] at dom ar pay
  have other : LanguageRow a₀ (M.succ (M.succ k)) τ (M.app e.lang w) := e.langs _ _ _ wt dom ar
  refine ⟨t,A,s,f,tb,dt,am,fm,pm,front,order,?_⟩
  rw [other.unique lang,map_at e.pm pay]
  exact truth

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
