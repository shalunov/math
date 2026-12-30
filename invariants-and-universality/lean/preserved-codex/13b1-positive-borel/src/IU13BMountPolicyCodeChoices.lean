import IU13BMountPolicyCodeReadCopy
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

variable (e : Equipped a₀ Tree Subtype High Cap)

/-- These are the actual responses used by the policy. Membership implies
original subtype membership. There is no assertion of the converse. -/
def Choices (e : Equipped a₀ Tree Subtype High Cap) (A : M.obj) :=
  ∀ w u, M.mem w e.atoms.types → M.mem u e.atoms.types →
    (M.atPair A w u ↔ M.atPair e.atoms.subtype w u ∧ e.atoms.node w M.empty M.empty ∧
      Repeats M M.omega Tower a₀.sats e.lang e.payload δ θ e.atoms.arity w u)

theorem Equipped.choices : ∃ A, Choices e A := by
  obtain ⟨R,r⟩ := e.repetition_table
  obtain ⟨A,h⟩ := M.relate e.atoms.types e.atoms.types
    (push e.atoms.subtype (push a₀.marks (push (M.ordered M.empty M.empty) (push e.payload (M.env R)))))
    (fun s => M.atPair (s 2) (s 0) (s 1) ∧ (∃ c b, M.atPair (s 3) (s 4) c ∧
      M.atPair (s 5) (s 0) b ∧ M.mem c b) ∧ M.atPair (s 6) (s 0) (s 1)) (by sets16410)
  refine ⟨A,?_⟩
  intro w u wt ut
  apply (h.2 _ _ wt ut).trans
  rw [e.auth]
  refine and_congr Iff.rfl (and_congr ?_ (r.2 _ _ wt ut))
  change (∃ c b, M.atPair a₀.marks (M.ordered M.empty M.empty) c ∧ M.atPair e.payload w b ∧ M.mem c b) ↔ _
  constructor
  · rintro ⟨c,b,mc,wb,m⟩
    exact ⟨c,mc,by rw [map_at e.pm wb]; exact m⟩
  rintro ⟨c,mc,m⟩
  exact ⟨c,_,mc,(e.pm.2 _ wt).2,m⟩

def Equipped.selected (A : M.obj) := e.bind A e.atoms.high e.atoms.cap

theorem Equipped.selected_legal (choices : Choices e A) (r : GStarRound M)
    (ut : M.mem r.u e.atoms.types) :
    GStarI (e.selected A).atoms r ↔ GStarI e.atoms r ∧ e.atoms.node r.w M.empty M.empty ∧
      Repeats M M.omega Tower a₀.sats e.lang e.payload δ θ e.atoms.arity r.w r.u := by
  constructor
  · rintro ⟨wt,ar,sel,hi,cap⟩
    obtain ⟨s,m,t⟩ := (choices _ _ wt ut).mp sel
    exact ⟨⟨wt,ar,s,hi,cap⟩,m,t⟩
  rintro ⟨⟨wt,ar,s,hi,cap⟩,m,t⟩
  exact ⟨wt,ar,(choices _ _ wt ut).mpr ⟨s,m,t⟩,hi,cap⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
