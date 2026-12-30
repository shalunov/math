import IU13BMountPolicyCodeLowerMinus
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

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

def CutWithin (M : ZFCModel.{0}) (X C J y x : M.obj) :=
  ∀ p, M.mem p X → (M.mem p x ↔ M.mem p C ∧ ∃ r, M.mem r X ∧ graphIn M X J p r ∧ M.mem r y)

theorem cutWithin_iff (tr : M.isTrans X) (cx : M.mem C X) (jx : M.mem J X)
    (yx : M.mem y X) (xx : M.mem x X) :
    CutWithin M X C J y x ↔ Rule5.MinusCut M C J y x := by
  have eq p (px : M.mem p X) :
      (∃ r, M.mem r X ∧ graphIn M X J p r ∧ M.mem r y) ↔ ∃ r, M.atPair J p r ∧ M.mem r y :=
    ⟨fun ⟨r,rx,h,k⟩ => ⟨r,(graphIn_iff tr jx px rx).mp h,k⟩,
      fun ⟨r,h,k⟩ => ⟨r,tr _ yx _ k,(graphIn_iff tr jx px (tr _ yx _ k)).mpr h,k⟩⟩
  constructor
  · intro h p
    have a px := (h p px).trans (and_congr Iff.rfl (eq p px))
    exact ⟨fun v => (a (tr _ xx _ v)).mp v,fun v => (a (tr _ cx _ v.1)).mpr v⟩
  intro h p px
  exact (h p).trans (and_congr Iff.rfl (eq p px).symm)

theorem cut_image (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (cx : M.mem C X) (jx : M.mem J X) (yx : M.mem y X) (xx : M.mem x X)
    (cut : Rule5.MinusCut M C J y x) :
    Rule5.MinusCut M (M.app j C) (M.app j J) (M.app j y) (M.app j x) := by
  have test : Adm M (fun N s => CutWithin M N (s 2) (s 3) (s 4) (s 5)) :=
    ((Emb.member M 0 5).iff ((Emb.member M 0 2).and
      (((graphIn_adm_wide M 12 3 0 1 (by decide) (by decide) (by decide)).and
        (Emb.member M 1 4)).some 1))).all 0
  let f := fun i : Nat => if i = 2 then C else if i = 3 then J else y
  have mem i (_ : i < 5) : M.mem (f i) X := by
    unfold f
    split
    · exact cx
    split <;> assumption
  have eq : CutWithin M X C J y x ↔
      CutWithin M Y (M.app j C) (M.app j J) (M.app j y) (M.app j x) :=
    elementary_transfer_parameters el test 5 f xx mem
  exact (cutWithin_iff ty (el.1.2 _ cx).1 (el.1.2 _ jx).1 (el.1.2 _ yx).1
    (el.1.2 _ xx).1).mp (eq.mp ((cutWithin_iff tx cx jx yx xx).mpr cut))

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
