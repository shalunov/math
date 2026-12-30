import IU13BMountPolicyCodeParser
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

def Words (M : ZFCModel.{0}) (Ω Two key : M.obj) :=
  ∃ q s t, key = M.ordered s t ∧ M.mem q Ω ∧ M.Map s q Two ∧ M.Map t q Ω

def Evaluates (M : ZFCModel.{0}) (zero q s t g : M.obj) :=
  ∃ S u key p, M.atPair g zero S ∧ key = M.ordered s t ∧ p = M.ordered key u ∧ M.mem p S ∧
    ∀ x, M.mem x u ↔ ∃ i j, M.mem i q ∧ j = M.succ i ∧ M.atPair g j x

theorem evaluates : Evaluates M M.empty q s t g ↔ Current.NodeAt M q s t g := by
  constructor
  · rintro ⟨S,u,_,_,gs,rfl,rfl,hit,r⟩
    refine ⟨S,u,gs,fun x => (r _).trans ⟨?_,?_⟩,hit⟩
    · rintro ⟨i,_,iq,rfl,p⟩
      exact ⟨i,iq,p⟩
    exact fun ⟨i,iq,p⟩ => ⟨i,_,iq,rfl,p⟩
  rintro ⟨S,u,gs,r,hit⟩
  refine ⟨S,u,_,_,gs,rfl,rfl,hit,fun x => (r _).trans ⟨?_,?_⟩⟩
  · exact fun ⟨i,iq,p⟩ => ⟨i,_,iq,rfl,p⟩
  rintro ⟨i,_,iq,rfl,p⟩
  exact ⟨i,iq,p⟩

def Record (M : ZFCModel.{0}) (Ω zero Two Raw Free z Window key mark : M.obj) :=
  ∃ c p name q s t m, M.mem c Raw ∧ p = M.ordered z key ∧ name = M.pair p p ∧
    mark = M.ordered c name ∧ key = M.ordered s t ∧ M.mem q Ω ∧ M.Map s q Two ∧ M.Map t q Ω ∧
    m = M.succ q ∧ (∀ i, M.atPair Free mark i → M.mem i m) ∧
      ∀ U Sat, M.atPair Window U Sat → ∀ g, M.Map g Ω U →
        (M.atPair Sat mark g ↔ Evaluates M zero q s t g)

theorem graph_exists (M : ZFCModel.{0}) (Raw Free z Window Codes : M.obj) :
    ∃ Requests Candidates, (∀ key, M.mem key Requests ↔ Words M M.omega M.two key) ∧
      M.Rel Requests Codes Candidates (Record M M.omega M.empty M.two Raw Free z Window) := by
  obtain ⟨A,r⟩ := Rule5.history_finite_words M M.two
  obtain ⟨B,b⟩ := Rule5.history_finite_words M M.omega
  obtain ⟨P,p⟩ := M.cartesian A B
  obtain ⟨D,h⟩ := M.cut P (push M.omega (M.env M.two))
    (fun s => Words M (s 1) (s 2) (s 0)) (by unfold Words; sets16410)
  have hd : ∀ key, M.mem key D ↔ Words M M.omega M.two key := by
    intro key
    refine (h _).trans ⟨fun x => x.2,fun x => ⟨?_,x⟩⟩
    obtain ⟨q,s,t,rfl,qw,sm,tm⟩ := x
    exact (p _).mpr ⟨s,t,(r _).mpr ⟨_,qw,sm⟩,(b _).mpr ⟨_,qw,tm⟩,rfl⟩
  obtain ⟨Y,y⟩ := M.relate D Codes (push M.omega (push M.empty (push M.two (push Raw
    (push Free (push z (M.env Window)))))))
    (fun s => Record M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (by unfold Record Evaluates; sets16410)
  exact ⟨D,Y,hd,y⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
