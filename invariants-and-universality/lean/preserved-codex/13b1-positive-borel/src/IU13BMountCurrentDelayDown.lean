import IU13BMountCurrentDelay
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

theorem Delay.initial (d : Delay M D S Γ Z)
    (node : M.mem (M.ordered (M.ordered s t) f) Z)
    (jw : M.mem j M.omega) (qm : M.Map q j M.two) (qs : M.sub q s)
    (bm : M.Map b j M.omega) (bt : M.sub b t) (um : M.Map u j Γ) (uf : M.sub u f) :
    M.mem (M.ordered (M.ordered q b) u) Z := by
  obtain ⟨k,_,sm,_,_,tests⟩ := d.read.mp node
  have jk : M.sub j k := fun _ h => (pair_domain sm (qs _ (qm.2 _ h).2)).1
  refine d.read.mpr ⟨_,jw,qm,bm,um,?_⟩
  intro i m ij im mj r a c rm match₀ am ab cm cu
  exact tests _ _ (jk _ ij) im (jk _ mj) _ _ _ rm
    (fun _ _ _ hi id ra => qs _ (match₀ _ _ _ hi id ra))
    am (fun _ h => bt _ (ab _ h)) cm (fun _ h => uf _ (cu _ h))

def Follows (M : ZFCModel.{0}) (D p q : M.obj) :=
  M.Map p M.omega M.two ∧ M.Map q M.omega M.two ∧
    ∀ i, M.mem i M.omega → M.app p (M.app D i) = M.app q i

theorem Delay.insert (d : Delay M D S Γ Z) (offset : Offset M D)
    (shift : Follows M D p q) (b : Every M Γ S q f) : Every M Γ Z p f := by
  refine ⟨b.1,?_⟩
  intro k s t u kw sm sp tm um uf
  refine d.read.mpr ⟨k,kw,sm,tm,um,?_⟩
  intro j m jk _ _ r a v rm eq am _ vm vu
  refine ⟨_,_,rfl,rfl,b.2 _ _ _ _ (M.omega_ord.1 _ kw _ jk) rm ?_ am vm (fun _ h => uf _ (vu _ h))⟩
  intro x hx
  obtain ⟨i,ij,rfl⟩ := rm.1 _ hx
  have iw := M.omega_ord.1 _ kw _ (M.omega_ord.2.1 _ kw _ jk _ ij)
  have io := eq _ _ _ ij (offset.1.2 _ iw).2 (rm.2 _ ij).2
  have val := (map_at shift.1 (sp _ io)).symm.trans (shift.2.2 _ iw)
  rw [val]
  exact (shift.2.1.2 _ iw).2

theorem later {n m : M.obj} (nw : M.mem n M.omega) (mw : M.mem m M.omega) :
    ∃ k, M.mem k M.omega ∧ M.mem n k ∧ M.mem m k := by
  rcases M.omega_ord.2.2 _ _ nw mw with rfl|lt|lt
  · exact ⟨_,M.laws.infinity.1.2 _ nw,at_top _ _,at_top _ _⟩
  · exact ⟨_,M.laws.infinity.1.2 _ mw,below_top lt,at_top _ _⟩
  exact ⟨_,M.laws.infinity.1.2 _ nw,at_top _ _,below_top lt⟩
end Current
end Arena
end IU13B1.Neeman
