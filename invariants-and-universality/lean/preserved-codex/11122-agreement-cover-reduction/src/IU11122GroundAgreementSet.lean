import IU11122NamedBorelFeed

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

/-- Openness relative to the signed line in its rational interval basis. -/
def LineOpen (V : ZFCModel.{0}) (S : V.obj) (P : V.obj → Prop) :=
  ∀ x, V.mem x S → P x → ∃ l r, LessQ V l r ∧ OpenTest V l r x ∧
    ∀ y, V.mem y S → OpenTest V l r y → P y

/-- Continuity tested on both subbasic types of strict rational rays. -/
def LineContinuous (V : ZFCModel.{0}) (S g : V.obj) :=
  V.Map g S S ∧ ∀ q, SignedQ V q →
    LineOpen V S (fun x => V.mem q (V.app g x)) ∧
    LineOpen V S (fun x => ∃ r, LessQ V r q ∧ ¬ V.mem r (V.app g x))

/-- Agreement for the specific ground null ideal supplied by the measure. -/
def AgreementFor (V : ZFCModel.{0}) (S β ν : V.obj) :=
  ∀ Z, V.Map Z S S → ∃ g A, LineContinuous V S g ∧ V.sub A S ∧
    NoNullHull V β ν A ∧ ∀ x, V.mem x A → V.app g x = V.app Z x

theorem line_local_basis (sq : ∀ q, V.mem q Q ↔ SignedQ V q)
    (cont : LineContinuous V S g) : LocalRayBasis V S Q g := by
  intro q mq x mx hit
  obtain ⟨l,r,lt,near,all⟩ := (cont.2 _ ((sq _).mp mq)).1 x mx hit
  obtain ⟨hl,hr,_⟩ := lessQ_iff.mp lt
  exact ⟨l,r,(sq l).mpr hl,(sq r).mpr hr,lt,near,all⟩

variable {N O Λ Ξ : V.obj}

/-- For the empty product use a singleton of zero symbols solely as
the dummy set. Its index restriction and its lookup domain are empty. -/
theorem ground_retention (cm : CodeMap V k S J L T W B C)
    (sc : SymbolChart V k S z S J W C π K Λ ρ N O Z d α β E H)
    (rd : PairReader V S π ρ Y F M) (pr : Probability V.toSets S β ν)
    (mg : Meas V.toSets S β S β g) (sub : V.sub A S)
    (pos : NoNullHull V β ν A) (eq : ∀ x, V.mem x A → V.app g x = V.app Z x)
    (zs : V.sub Ξ S) (null : UniversallyNullOn V S β Ξ)
    (range : ∀ i, V.mem i k → V.mem (V.app z i) Ξ) :
    ∃ A₀ Q I C₀ f h U D, V.sub A₀ A ∧ NoNullHull V β ν A₀ ∧
      IndexRestriction V k z Q I C₀ f h ∧ RetainedRosters V k S z W C N A₀ I C₀ h U D := by
  by_cases ke : k = V.empty
  · obtain ⟨o,_,zero⟩ := projection_zero sc.sym.1
    obtain ⟨n,mn,f,mf,inj,_⟩ := fin_single V o
    have small : V.AtMost (V.singleton o) V.omega :=
      ZFCModel.trans (M := V) ⟨f,mf,inj⟩ (sub_bound (V.omega_ord.1 _ mn))
    obtain ⟨I,C₀,u,h,res⟩ := restrict_symbol_indices sc.sym small
    obtain ⟨U,D,rows⟩ := retained_rosters cm sc res sub (by
      intro x mx v mv
      obtain ⟨_,row⟩ := stored_indices cm sc (sub x mx)
      exact (Forcing.singleton_iff V.laws _ _).mpr (zero_unique ((stored_indices_empty row ke).2 _ mv) zero))
    exact ⟨A,_,I,C₀,u,h,U,D,fun _ m => m,pos,res,rows⟩
  have labels (x) (mx : V.mem x S) (n) (mn : V.mem n V.omega) :
      V.mem (V.app (V.app N x) n) Ξ := by
    obtain ⟨_,row⟩ := stored_indices cm sc mx
    obtain ⟨ml,read⟩ := row.2.1.2.resolve_left (fun a => ke a.1)
    rw [read _ mn]
    exact range _ (ml.2 _ mn).1
  obtain ⟨_,_,_,Q,A₀,I,C₀,f,h,U,D,_,_,_,_,incl,_,_,_,_,keep,res,rows⟩ :=
    ground_index_roster cm sc rd pr mg sub eq zs null labels
  exact ⟨A₀,Q,I,C₀,f,h,U,D,incl,keep pos,res,rows⟩

end
end IU11122
