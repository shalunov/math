import IU13BMountPolicyCodePeaks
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

variable (ps : Parser M δ W Prod Raw F EncName Pool Names Var namedδ Global Par Codes Free
    EL ER ML MR Mk Fl Fr Bdy Window)
include ps

theorem Parser.empty_rows :
    M.mem M.empty Names ∧ Variables M Var M.empty Global ∧ Constant M Var M.empty Global δ ∧
    ∃ idx, Rule5.Frame.Uniform.Family M Prod Raw idx Window F M.empty Var Global := by
  have nm := (ps.finite M.empty).mpr ⟨M.empty,M.empty,M.laws.infinity.1.1,Calculus.empty_map M Pool,
    fun _ h => (M.laws.empty_spec _ h).elim⟩
  refine ⟨nm,?_,⟨_,ps.book.globalNat,ps.book.globalVar,?_⟩,?_⟩
  · intro i iw
    obtain ⟨t,tw,var,g⟩ := ps.book.variables _ iw
    exact ⟨t,tw,var,fun _ h => M.laws.empty_spec _ h,fun _ h => g ((ps.gl _ _).mp h).1⟩
  · intro x
    exact ⟨fun a => a.elim (fun h => (M.laws.empty_spec _ h).elim)
      (fun h => ((ps.gl _ _).mp h).2),fun eq => .inr ((ps.gl _ _).mpr ⟨rfl,eq⟩)⟩
  obtain ⟨idx,id⟩ := identity_exists M
  refine ⟨idx,ps.sy,id,?_⟩
  intro U Sat us
  obtain ⟨tr,du,sub,frozen⟩ := ps.stage _ _ us
  refine frozen_compiler_rows ps.sy id ps.rawFree tr
    (tr _ (sub _ (parse_raw_rank ps.inc ps.lev ps.sy))) ps.prod nm ?_ ps.dec frozen
  intro j v e
  rcases e with h|h
  · exact (M.laws.empty_spec _ h).elim
  rw [((ps.gl _ _).mp h).2]
  exact du

omit ps in
def Plain (M : ZFCModel.{0}) (Raw Free zero q p : M.obj) :=
  (∃ c, M.mem c Raw ∧ p = M.ordered c zero) ∧
    ∃ a, a = M.succ q ∧ ∀ i, M.atPair Free p i → M.mem i a

theorem Parser.tests (qw : M.mem q M.omega) :
    ∃ p c, M.mem p Codes ∧ M.mem c Codes ∧ Plain M Raw Free M.empty q p ∧ Plain M Raw Free M.empty q c ∧
      ∀ U Sat, M.atPair Window U Sat → ∀ g, M.Map g M.omega U →
        (M.atPair Sat p g ↔ Tall M U δ (M.app g M.empty) (M.app g q)) ∧
        (M.atPair Sat c g ↔ Latest M U (M.app g q)) := by
  obtain ⟨nm,vars,ct,idx,rows⟩ := ps.empty_rows
  obtain ⟨p,c,valid⟩ := two_tests rows vars (fun _ _ h => ⟨(ps.stage _ _ h).1,(ps.stage _ _ h).2.1⟩) ct qw
  obtain ⟨U,Sat,us⟩ := ps.nonempty
  have read (p : M.obj) (T : M.obj → Prop) (comp : Compiled M Raw U Sat F M.empty (M.succ q) p T) :
      M.mem p Codes ∧ Plain M Raw Free M.empty q p := by
    obtain ⟨c,cr,e,dep⟩ := comp.1
    refine ⟨(ps.prod _).mpr ⟨_,_,cr,nm,e⟩,⟨c,cr,e⟩,_,rfl,?_⟩
    intro i pi
    rw [e] at pi
    exact (ps.lift _ _ cr nm i).mp pi |>.elim (dep i)
  obtain ⟨pc,pp⟩ := read p _ (valid _ _ us).1
  obtain ⟨cc,cp⟩ := read c _ (valid _ _ us).2
  exact ⟨p,c,pc,cc,pp,cp,fun _ _ h _ gm =>
    ⟨(valid _ _ h).1.2 _ gm,(valid _ _ h).2.2 _ gm⟩⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
