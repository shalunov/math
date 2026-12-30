import IU13BMountCurrentBitRead
import IU13BNativeRule5MountParity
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

theorem interleave (clk : GStarBinaryClock M Clock) (l r : M.obj) :
    ∃ p, Read M Clock p l r := by
  obtain ⟨D,d⟩ := M.relate M.omega M.two
    (push Clock (push M.omega (push M.one (push l (M.env r)))))
    (fun s => s 1 = s 4 ↔ ∃ i j, M.mem i (s 3) ∧ M.atPair (s 2) i j ∧
      ((s 0 = j ∧ M.mem i (s 5)) ∨ (s 0 = M.succ j ∧ M.mem i (s 6)))) (by sets16410)
  change M.Rel M.omega M.two D (fun k b => b = M.one ↔ ∃ i j, M.mem i M.omega ∧ M.atPair Clock i j ∧
    ((k = j ∧ M.mem i l) ∨ (k = M.succ j ∧ M.mem i r))) at d
  obtain ⟨p,m,h⟩ := select d (fun _ _ => bit M _)
  obtain ⟨inj,odd⟩ := clk.slots_distinct
  refine ⟨p,m,?_⟩
  intro i iw
  obtain ⟨cw,c⟩ := clk.1.2 _ iw
  rw [h _ cw,h _ (M.laws.infinity.1.2 _ cw)]
  constructor
  · refine ⟨?_,fun a => ⟨_,_,iw,c,.inl ⟨rfl,a⟩⟩⟩
    rintro ⟨j,n,jw,jn,(⟨e,jl⟩|⟨e,_⟩)⟩
    · rwa [inj i j iw jw (e.trans (map_at clk.1 jn).symm)]
    exact (odd i j iw jw (e.trans (congrArg M.succ (map_at clk.1 jn).symm))).elim
  refine ⟨?_,fun a => ⟨_,_,iw,c,.inr ⟨rfl,a⟩⟩⟩
  rintro ⟨j,n,jw,jn,(⟨e,_⟩|⟨e,jr⟩)⟩
  · exact (odd j i jw iw ((map_at clk.1 jn).trans e.symm)).elim
  rw [← map_at clk.1 jn] at e
  rwa [inj i j iw jw (M.succ_inj cw (clk.1.2 _ jw).1 e)]

theorem split (clk : GStarBinaryClock M Clock) (pm : M.Map p M.omega M.two) :
    ∃ l r, real M l ∧ real M r ∧ Read M Clock p l r := by
  obtain ⟨l,left⟩ := M.cut M.omega (push Clock (push p (M.env M.one)))
    (fun s => ∃ j, M.atPair (s 1) (s 0) j ∧ M.atPair (s 2) j (s 3)) (by sets16410)
  obtain ⟨r,right⟩ := M.cut M.omega (push Clock (push p (M.env M.one)))
    (fun s => ∃ j o, M.atPair (s 1) (s 0) j ∧ o = M.succ j ∧ M.atPair (s 2) o (s 3)) (by sets16410)
  refine ⟨l,r,(M.laws.power_spec _ _).mpr (fun _ h => ((left _).mp h).1),
    (M.laws.power_spec _ _).mpr (fun _ h => ((right _).mp h).1),pm,?_⟩
  intro i iw
  obtain ⟨cw,c⟩ := clk.1.2 _ iw
  refine ⟨⟨fun u => (left _).mpr ⟨iw,_,c,(one_at pm cw).mpr u⟩,?_⟩,
    ⟨fun u => (right _).mpr ⟨iw,_,_,c,rfl,(one_at pm (M.laws.infinity.1.2 _ cw)).mpr u⟩,?_⟩⟩
  · intro h
    obtain ⟨_,j,a,b⟩ := (left _).mp h
    change M.atPair Clock i j at a
    rw [map_at clk.1 a]
    exact map_at pm b
  intro h
  obtain ⟨_,j,_,a,rfl,b⟩ := (right _).mp h
  change M.atPair Clock i j at a
  rw [map_at clk.1 a]
  exact map_at pm b
end Current
end Arena
end IU13B1.Neeman
