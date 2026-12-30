import IU13BMountPolicyCodeFirstPackets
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

theorem scoped_eq (sx : codes M n X S) (xu : M.sub X U)
    (ni : M.mem i n) (nj : M.mem j n) (a : atom M S D i j True) :
    M.mem D (M.power S) ∧ Rule5.Scope.Equality M U S D i j := by
  refine ⟨(M.laws.power_spec _ _).mpr (fun _ h => ((a _).mp h).1),?_⟩
  intro s _
  rw [a]
  apply and_congr_right
  intro ss
  have m := (sx _).mp ss
  constructor
  · intro h
    exact ⟨_,xu _ (m.2 _ ni).1,_,xu _ (m.2 _ nj).1,(m.2 _ ni).2,(m.2 _ nj).2,
      (h.resolve_right (fun k => k.1 trivial)).2⟩
  rintro ⟨x,_,y,_,ix,jy,eq⟩
  exact .inl ⟨trivial,(map_at m ix).trans (eq.trans (map_at m jy).symm)⟩

theorem scoped_mem (sx : codes M n X S) (xu : M.sub X U)
    (ni : M.mem i n) (nj : M.mem j n) (a : atom M S D i j False) :
    M.mem D (M.power S) ∧ Rule5.Scope.Membership M U S D i j := by
  refine ⟨(M.laws.power_spec _ _).mpr (fun _ h => ((a _).mp h).1),?_⟩
  intro s _
  rw [a]
  apply and_congr_right
  intro ss
  have m := (sx _).mp ss
  constructor
  · intro h
    exact ⟨_,xu _ (m.2 _ ni).1,_,xu _ (m.2 _ nj).1,(m.2 _ ni).2,(m.2 _ nj).2,
      (h.resolve_left (fun k => k.1)).2⟩
  rintro ⟨x,_,y,_,ix,jy,xy⟩
  exact .inr ⟨id,by rw [map_at m ix,map_at m jy]; exact xy⟩

theorem scoped_project (sx : codes M n X S) (xu : M.sub X U)
    (dp : M.mem D (M.power S)) (a : project M n X D i L) :
    M.mem L (M.power S) ∧ Rule5.Scope.Project M U n S D i L := by
  constructor
  · apply (M.laws.power_spec _ _).mpr
    intro s h
    obtain ⟨_,_,sm,_⟩ := (a _).mp h
    exact (sx _).mpr sm
  intro s _
  rw [a]
  constructor
  · rintro ⟨t,td,sm,tm,matchAt⟩
    refine ⟨(sx _).mpr sm,t,td,?_⟩
    intro j jn ji
    exact ⟨_,xu _ (sm.2 _ jn).1,(sm.2 _ jn).2,by rw [matchAt _ jn ji]; exact (tm.2 _ jn).2⟩
  rintro ⟨ss,t,td,rest⟩
  have sm := (sx _).mp ss
  have tm := (sx _).mp ((M.laws.power_spec _ _).mp dp _ td)
  refine ⟨t,td,sm,tm,?_⟩
  intro j jn ji
  obtain ⟨_,_,a,b⟩ := rest _ jn ji
  exact (map_at sm a).trans (map_at tm b).symm

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
