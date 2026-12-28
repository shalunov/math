import IU11121RowsUniformOrder
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

def ApartConditions (V : ZFCModel.{0}) (E A : V.obj) :=
  ∀ x y z, V.mem x A → V.mem y A → V.atPair E z x → V.atPair E z y → x = y

theorem dense_frontier (P : Presentation O) (val : ∀ p, V.mem p D → O.valid p)
    (dense : ∀ p, O.valid p → ∃ q, Forcing.Refines O q p ∧ V.mem q D) :
    ∃ A, V.sub A D ∧ ApartConditions V P.edges A ∧ ∀ G, Generic O G → ∃ p ∈ G, V.mem p A := by
  obtain ⟨B,hB⟩ := V.cut (V.power D) (V.env P.edges)
    (fun z => ApartConditions V (z 1) (z 0)) (by unfold ApartConditions;sets16410)
  have family (X) : V.mem X B ↔ V.sub X D ∧ ApartConditions V P.edges X := by
    rw [hB,V.laws.power_spec]
    rfl
  have nil (x) : V.sub V.empty x := fun _ h => (V.laws.empty_spec _ h).elim
  have zero := (family _).mpr ⟨nil D,fun _ _ _ h => (V.laws.empty_spec _ h).elim⟩
  have line (c) (sub : V.sub c B) (ch : Line V c) (_ : ∃ x, V.mem x c) :
      V.mem (V.sUnion c) B := by
    apply (family _).mpr
    constructor
    · intro x mx
      obtain ⟨a,ma,h⟩ := (V.laws.union_spec _ _).mp mx
      exact ((family _).mp (sub _ ma)).1 _ h
    intro x y z mx my
    obtain ⟨a,ma,h⟩ := (V.laws.union_spec _ _).mp mx
    obtain ⟨b,mb,k⟩ := (V.laws.union_spec _ _).mp my
    rcases ch a b ma mb with e|e
    · exact ((family _).mp (sub _ mb)).2 x y z (e _ h) k
    exact ((family _).mp (sub _ ma)).2 x y z h (e _ k)
  obtain ⟨A,mA,maxA⟩ := ProductSpace.maximal zero (fun _ _ => nil _) line
  obtain ⟨sub,apart⟩ := (family _).mp mA
  have meets (a) (ma : V.mem a D) : ∃ b z, V.mem b A ∧ V.atPair P.edges z a ∧
      V.atPair P.edges z b := by
    by_contra no
    have ext : V.mem (V.adjoin A a) B := by
      apply (family _).mpr
      constructor
      · intro t mt
        exact ((V.adjoin_iff _ _ _).mp mt).elim (sub _) fun e => e.symm ▸ ma
      intro x y z mx my zx zy
      rcases (V.adjoin_iff _ _ _).mp mx with h|rfl <;>
        rcases (V.adjoin_iff _ _ _).mp my with k|rfl
      · exact apart _ _ _ h k zx zy
      · exact (no ⟨_,_,h,zy,zx⟩).elim
      · exact (no ⟨_,_,k,zx,zy⟩).elim
      · rfl
    have eq := maxA _ ext fun _ m => (V.adjoin_iff _ _ _).mpr (.inl m)
    have h : V.mem a A := eq ▸ (V.adjoin_iff A a a).mpr (.inr rfl)
    have e := (P.edge _ _).mpr (Forcing.self (val _ ma))
    exact no ⟨_,_,h,e,e⟩
  obtain ⟨F,hF⟩ := V.cut P.carrier (push A (V.env P.edges))
    (fun z => ∃ b, V.mem b (z 1) ∧ V.atPair (z 2) (z 0) b) (by sets16410)
  refine ⟨A,sub,apart,?_⟩
  intro G g
  obtain ⟨p,mp,h|bad⟩ := g.ground F
  · obtain ⟨_,b,mb,e⟩ := (hF _).mp h
    exact ⟨b,g.weaker _ mp _ ((P.edge _ _).mp e),mb⟩
  obtain ⟨a,l,m⟩ := dense _ (g.valid _ mp)
  obtain ⟨b,z,mb,za,zb⟩ := meets _ m
  have L := ((P.edge _ _).mp za).trans l
  exact (bad _ L ((hF _).mpr ⟨(P.valid _).mpr L.1,b,mb,zb⟩)).elim

end
end IU11121.Spectra.FreshRows
