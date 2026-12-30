import IU13BMountLowerBranch
import IU13BNativeRule5MountBranch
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

def Alphabet (V : ZFCModel.{0}) (δ Γ : V.obj) :=
  ∀ v, V.mem v Γ ↔ ∃ b c e β, V.mem b V.two ∧ V.mem c V.two ∧ V.mem e V.two ∧
    V.mem β δ ∧ v = V.ordered (V.ordered b c) (V.ordered e β)

theorem alphabet (M : ZFCModel.{0}) (δ : M.obj) : ∃ Γ, Alphabet M δ Γ := by
  obtain ⟨P,p⟩ := M.cartesian M.two M.two
  obtain ⟨Q,q⟩ := M.cartesian M.two δ
  obtain ⟨Γ,g⟩ := M.cartesian P Q
  refine ⟨Γ,fun v => (g _).trans ⟨?_,?_⟩⟩
  · rintro ⟨u,w,i,j,rfl⟩
    obtain ⟨b,c,hb,hc,rfl⟩ := (p _).mp i
    obtain ⟨e,β,he,hβ,rfl⟩ := (q _).mp j
    exact ⟨_,_,_,_,hb,hc,he,hβ,rfl⟩
  rintro ⟨b,c,e,β,hb,hc,he,hβ,rfl⟩
  exact ⟨_,_,(p _).mpr ⟨_,_,hb,hc,rfl⟩,(q _).mpr ⟨_,_,he,hβ,rfl⟩,rfl⟩

def Letter (V : ZFCModel.{0}) (w b c e β : V.obj) :=
  ∃ l r, w = V.ordered l r ∧ l = V.ordered b c ∧ r = V.ordered e β

theorem letter_iff {c : M.obj} : Letter M w b c e β ↔
    w = M.ordered (M.ordered b c) (M.ordered e β) := by
  constructor
  · rintro ⟨_,_,rfl,rfl,rfl⟩
    rfl
  exact fun h => ⟨_,_,h,rfl,rfl⟩

theorem Letter.unique {c b' c' e' β' : M.obj} (u : Letter M w b c e β)
    (v : Letter M w b' c' e' β') : b = b' ∧ c = c' ∧ e = e' ∧ β = β' := by
  obtain ⟨l,r⟩ := ordered_inj (M := M) ((letter_iff.mp u).symm.trans (letter_iff.mp v))
  exact ⟨(ordered_inj (M := M) l).1,(ordered_inj (M := M) l).2,ordered_inj (M := M) r⟩

def Digit (V : ZFCModel.{0}) (one w i z a x g : V.obj) :=
  ∃ b c e β, Letter V w b c e β ∧ (b = one ↔ V.mem i z) ∧
    (c = one ↔ V.mem i a) ∧ (e = one ↔ V.mem i x) ∧ V.atPair g i β

def Spells (V : ZFCModel.{0}) (Γ f z a x g : V.obj) :=
  V.Map f V.omega Γ ∧ ∀ i, V.mem i V.omega → Digit V V.one (V.app f i) i z a x g

theorem bit (M : ZFCModel.{0}) (r : Prop) : ∃ b, M.mem b M.two ∧ (b = M.one ↔ r) := by
  by_cases h : r
  · exact ⟨_,(IU11121.Forcing.two_iff M.laws _).mpr (.inr rfl),iff_of_true rfl h⟩
  exact ⟨_,(IU11121.Forcing.two_iff M.laws _).mpr (.inl rfl),
    iff_of_false (Ne.symm (IU11121.Forcing.one_ne M.laws)) h⟩

theorem encode (abc : Alphabet M δ Γ) (g₀ : M.Map g M.omega δ) (z a x : M.obj) :
    ∃ f, Spells M Γ f z a x g := by
  obtain ⟨P,p⟩ := M.relate M.omega Γ (push M.one (push z (push a (push x (M.env g)))))
    (fun s => Digit M (s 2) (s 1) (s 0) (s 3) (s 4) (s 5) (s 6))
    (by unfold Digit Letter; sets16410)
  change M.Rel M.omega Γ P (fun i w => Digit M M.one w i z a x g) at p
  have exists_digit i (iw : M.mem i M.omega) : ∃ w, M.mem w Γ ∧ Digit M M.one w i z a x g := by
    obtain ⟨u,hu,uz⟩ := bit M (M.mem i z)
    obtain ⟨v,hv,va⟩ := bit M (M.mem i a)
    obtain ⟨e,he,ex⟩ := bit M (M.mem i x)
    exact ⟨_,(abc _).mpr ⟨_,_,_,_,hu,hv,he,(g₀.2 _ iw).1,rfl⟩,
      _,_,_,_,letter_iff.mpr rfl,uz,va,ex,(g₀.2 _ iw).2⟩
  obtain ⟨f,m,h⟩ := select p exists_digit
  exact ⟨f,m,h⟩
end Current
end Arena
end IU13B1.Neeman
