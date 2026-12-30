import IU13BMountCurrentDelayReverse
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

def Stay (V : ZFCModel.{0}) (D : V.obj) :=
  Offset V D ∧ ∀ i, V.mem i V.omega → V.app D i = i

def Advance (V : ZFCModel.{0}) (D : V.obj) :=
  Offset V D ∧ ∀ i, V.mem i V.omega → V.app D i = V.succ i

theorem offsets (M : ZFCModel.{0}) : (∃ D, Stay M D) ∧ (∃ D, Advance M D) := by
  obtain ⟨A,a⟩ := M.relate M.omega M.omega (M.env M.empty) (fun s => s 1 = s 0) (by sets16410)
  obtain ⟨B,b⟩ := M.relate M.omega M.omega (M.env M.empty)
    (fun s => s 1 = M.succ (s 0)) (by sets16410)
  change M.Rel M.omega M.omega A (fun x y => y = x) at a
  change M.Rel M.omega M.omega B (fun x y => y = M.succ x) at b
  obtain ⟨i,m,r⟩ := select a (fun _ h => ⟨_,h,rfl⟩)
  obtain ⟨d,n,s⟩ := select b (fun _ h => ⟨_,M.laws.infinity.1.2 _ h,rfl⟩)
  refine ⟨⟨i,⟨m,?_⟩,r⟩,d,⟨n,?_⟩,s⟩
  · intro x y xw yw xy
    rwa [r _ xw,r _ yw]
  intro x y xw yw xy
  rw [s _ xw,s _ yw]
  rcases M.omega_ord.2.2 _ _ (M.laws.infinity.1.2 _ xw) yw with e|e|e
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact below_top e
  rcases (M.mem_succ _ _).mp e with l|l
  · exact (not_self M _ (M.omega_ord.2.1 _ xw _ l _ xy)).elim
  exact (not_self M _ (l ▸ xy)).elim

theorem Advance.raw (advance : Advance M D) (clk : GStarBinaryClock M Clock)
    (p₀ : Read M Clock p l r) (drop : DropBit M l x) :
    ∃ q, Follows M D p q ∧ Read M Clock q r x := by
  obtain ⟨H,h⟩ := M.relate M.omega M.two (push D (M.env p))
    (fun s => ∃ a, M.atPair (s 2) (s 0) a ∧ M.atPair (s 3) a (s 1)) (by sets16410)
  change M.Rel M.omega M.two H (fun i b => ∃ a, M.atPair D i a ∧ M.atPair p a b) at h
  obtain ⟨q,m,ev⟩ := select h (by
    intro i iw
    obtain ⟨u,v⟩ := advance.1.1.2 _ iw
    exact ⟨_,(p₀.1.2 _ u).1,_,v,(p₀.1.2 _ u).2⟩)
  have val i (iw : M.mem i M.omega) : M.app p (M.app D i) = M.app q i := by
    obtain ⟨a,ia,pa⟩ := ev _ iw
    rw [map_at advance.1.1 ia,map_at p₀.1 pa]
  refine ⟨q,⟨p₀.1,m,val⟩,m,?_⟩
  intro i iw
  have a := (clk.1.2 _ iw).1
  have b := M.laws.infinity.1.2 _ a
  rw [←val _ a,←val _ b,advance.2 _ a,advance.2 _ b,←clk.2.2.1 _ iw]
  exact ⟨(p₀.2 _ iw).2,(p₀.2 _ (M.laws.infinity.1.2 _ iw)).1.trans (drop _ iw).symm⟩
end Current
end Arena
end IU13B1.Neeman
