import IU13BMountCurrentVisible
import RelayGameRoleShiftNative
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
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

/-- The identity and the one-move shift share the same finite play test.
Only completed segments are tested. The empty word is always a node. -/
def Agrees (M : ZFCModel.{0}) (D s q j : M.obj) :=
  ∀ i u b, M.mem i j → M.atPair D i u → M.atPair q i b → M.atPair s u b

def Tests (M : ZFCModel.{0}) (D S Ω Two Γ k s b u : M.obj) :=
  ∀ j m, M.mem j k → M.atPair D j m → M.mem m k →
    ∀ q t v, M.Map q j Two → Agrees M D s q j →
      M.Map t j Ω → M.sub t b → M.Map v j Γ → M.sub v u →
        ∃ a z, a = M.ordered q t ∧ z = M.ordered a v ∧ M.mem z S

def Delay (M : ZFCModel.{0}) (D S Γ Z : M.obj) :=
  ∀ z, M.mem z Z ↔ ∃ k s t v, z = M.ordered (M.ordered s t) v ∧ M.mem k M.omega ∧
    M.Map s k M.two ∧ M.Map t k M.omega ∧ M.Map v k Γ ∧ Tests M D S M.omega M.two Γ k s t v

def Offset (M : ZFCModel.{0}) (D : M.obj) :=
  M.Map D M.omega M.omega ∧ ∀ i j, M.mem i M.omega → M.mem j M.omega →
    M.mem i j → M.mem (M.app D i) (M.app D j)

theorem delay (M : ZFCModel.{0}) (D S Γ : M.obj) : ∃ Z, Delay M D S Γ Z := by
  obtain ⟨B,b⟩ := Rule5.history_finite_words M M.two
  obtain ⟨N,n⟩ := Rule5.history_finite_words M M.omega
  obtain ⟨L,l⟩ := Rule5.history_finite_words M Γ
  obtain ⟨P,p⟩ := M.cartesian B N
  obtain ⟨Q,q⟩ := M.cartesian P L
  obtain ⟨Z,r⟩ := M.cut Q (push M.omega (push M.two (push Γ (push D (M.env S)))))
    (fun h => ∃ k s t f a, h 0 = M.ordered a f ∧ a = M.ordered s t ∧ M.mem k (h 1) ∧
      M.Map s k (h 2) ∧ M.Map t k (h 1) ∧ M.Map f k (h 3) ∧
      Tests M (h 4) (h 5) (h 1) (h 2) (h 3) k s t f)
    (by unfold Tests Agrees; sets16410)
  refine ⟨Z,fun v => (r _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,k,s,t,f,a,rfl,rfl,t₀⟩
    exact ⟨k,s,t,f,rfl,t₀⟩
  rintro ⟨k,s,t,f,rfl,kw,sm,tm,fm,w⟩
  exact ⟨(q _).mpr ⟨_,_,(p _).mpr ⟨_,_,(b _).mpr ⟨_,kw,sm⟩,(n _).mpr ⟨_,kw,tm⟩,rfl⟩,
    (l _).mpr ⟨_,kw,fm⟩,rfl⟩,k,s,t,f,_,rfl,rfl,kw,sm,tm,fm,w⟩

theorem Delay.read (d : Delay M D S Γ Z) :
    M.mem (M.ordered (M.ordered s t) f) Z ↔
    ∃ k, M.mem k M.omega ∧ M.Map s k M.two ∧ M.Map t k M.omega ∧ M.Map f k Γ ∧
      Tests M D S M.omega M.two Γ k s t f := by
  refine (d _).trans ⟨?_,fun ⟨k,h⟩ => ⟨k,s,t,f,rfl,h⟩⟩
  rintro ⟨k,a,b,c,eq,h⟩
  obtain ⟨e,rfl⟩ := ordered_inj (M := M) eq
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  exact ⟨k,h⟩

theorem Delay.start (d : Delay M D S Γ Z) :
    M.mem (M.ordered (M.ordered M.empty M.empty) M.empty) Z :=
  d.read.mpr ⟨_,M.laws.infinity.1.1,Calculus.empty_map M _,Calculus.empty_map M _,
    Calculus.empty_map M _,fun _ _ h => (M.laws.empty_spec _ h).elim⟩
end Current
end Arena
end IU13B1.Neeman
