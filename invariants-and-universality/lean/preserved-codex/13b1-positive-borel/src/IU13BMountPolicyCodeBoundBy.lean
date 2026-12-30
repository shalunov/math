import IU13BMountPolicyCodeMarked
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

/-- Finite-rank test in the very structure interpreting the type.
The witnesses, including the graph of the ordinal measure, belong to U. -/
def BoundBy (M : ZFCModel.{0}) (U x β : M.obj) : Prop :=
  ∃ D, M.mem D U ∧ ∃ f, M.mem f U ∧ M.isTrans D ∧ M.mem x D ∧ M.Map f D β ∧
    ∀ a, M.mem a D → ∀ b, M.mem b a → ∀ i, M.mem i β → ∀ j, M.mem j β →
      M.atPair f a i → M.atPair f b j → M.mem j i

theorem BoundBy.sound (cert : BoundBy M U x β) (o : M.Ordinal θ)
    (v : levels M θ Tower) (bt : M.mem β (M.succ θ)) : M.mem x (M.app Tower β) := by
  obtain ⟨D,_,f,_,tr,xd,fm,down⟩ := cert
  obtain ⟨_,tm⟩ := v.1
  obtain ⟨B,h⟩ := M.cut D (push f (M.env Tower)) (fun s =>
    ∃ i V, M.atPair (s 1) (s 0) i ∧ M.atPair (s 2) i V ∧ ¬M.sub (s 0) V) (by int16410)
  change ∀ y, M.mem y B ↔ M.mem y D ∧ ∃ i V, M.atPair f y i ∧ M.atPair Tower i V ∧ ¬M.sub y V at h
  have le y (yd : M.mem y D) := below_top (below_le o bt (fm.2 _ yd).1)
  have ok y (yd : M.mem y D) : M.sub y (M.app Tower (M.app f y)) := by
    by_contra bad
    obtain ⟨a,ab,low⟩ := M.laws.foundation B (nonempty_set
      ((h _).mpr ⟨yd,_,_,(fm.2 _ yd).2,(tm.2 _ (le y yd)).2,bad⟩))
    obtain ⟨ad,i,V,ai,tv,no⟩ := (h _).mp ab
    rw [← map_at fm ai] at tv
    rw [← map_at tm tv] at no
    apply no
    intro b ba
    have bd := tr _ ad _ ba
    have drop := down _ ad _ ba _ (fm.2 _ ad).1 _ (fm.2 _ bd).1 (fm.2 _ ad).2 (fm.2 _ bd).2
    refine (v.2 _ (le _ ad) _).mpr ⟨_,drop,?_⟩
    exact Classical.byContradiction fun notSub => low _ ba ((h _).mpr
      ⟨bd,_,_,(fm.2 _ bd).2,(tm.2 _ (le _ bd)).2,notSub⟩)
  exact (v.2 _ bt x).mpr ⟨_,(fm.2 _ xd).1,ok x xd⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
