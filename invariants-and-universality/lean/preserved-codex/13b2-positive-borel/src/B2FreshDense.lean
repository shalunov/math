import B2ProjectionArena
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

/-- The availability test is in the ground. It only quantifies over
    individual finite prefixes of the collapse, never a generic play. -/
def freshRows (V : ZFCModel.{0}) (δ A J : V.obj) :=
  ∀ n p, V.mem n V.omega → V.Map p n δ →
    ∃ a, V.mem a δ ∧ V.mem a A ∧ ∀ i, V.mem i n → V.atPair J (V.app p i) a

def freshRowHit (V : ZFCModel.{0}) (A J b ω q : V.obj) :=
  ∃ n a, V.mem n ω ∧ V.mem b n ∧ V.mem a A ∧ V.atPair q n a ∧
    ∀ i, V.mem i n → ∃ y, V.atPair q i y ∧ V.atPair J y a

theorem freshRows.dense (t : freshRows V δ A J) (a : V.mem u δ) (w : V.mem b V.omega) :
    ∃ D, (∀ q, V.mem q D ↔ LevyCondition V δ q ∧ freshRowHit V A J b V.omega q) ∧
      ∀ p, (levyOrder V δ).valid p → ∃ q, V.mem q D ∧
        IU11121.Forcing.Refines (levyOrder V δ) q p := by
  let M := levyPresentation V δ
  obtain ⟨D,h⟩ := V.cut M.carrier (push A (push J (push b (V.env V.omega))))
    (fun s => freshRowHit V (s 1) (s 2) (s 3) (s 4) (s 0)) (by unfold freshRowHit; sets16410)
  have entry : ∀ q, V.mem q D ↔ LevyCondition V δ q ∧ freshRowHit V A J b V.omega q :=
    fun q => (h q).trans (and_congr (M.valid _) Iff.rfl)
  refine ⟨D,entry,?_⟩
  intro p v
  obtain ⟨C,c,k⟩ := levy_domain_dense V δ b u w a
  obtain ⟨r,cr,vr,_,pr⟩ := k p v
  obtain ⟨_,y,_,e⟩ := (c _).mp cr
  obtain ⟨n,nw,rn⟩ := vr
  have bn := (pair_domain rn.map e).1
  obtain ⟨z,zd,za,j⟩ := t _ _ nw rn.map
  have s : V.sub n (V.succ n) := fun _ k => (V.mem_succ _ _).mpr (.inl k)
  obtain ⟨q,qm,l,hit⟩ := levy_extend_domain rn.map s zd
  have g : LevyCondition V δ q := ⟨_,V.laws.infinity.1.2 _ nw,LevyGraph.of_map qm⟩
  have nz := hit n ((V.mem_succ _ _).mpr (.inr rfl)) (fun h => not_self h)
  exact ⟨q,(entry _).mpr ⟨g,n,z,nw,bn,za,nz,fun i f =>
    ⟨_,l _ (rn.map.2 _ f).2,j _ f⟩⟩,g,v,fun _ f => l _ (pr _ f)⟩


end IU13B2.Dyadic.InternalTree.Loom
