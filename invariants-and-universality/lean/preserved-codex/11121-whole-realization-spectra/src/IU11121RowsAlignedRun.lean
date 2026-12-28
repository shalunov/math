import IU11121RowsCountableLower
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
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

def Aligned (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N car p q i j : V.obj) :=
  ∃ r, ReadyAt V κ Φ N car p r i ∧ ReadyAt V κ Φ N car q r j ∧ Guarded V q p i

theorem UniversalCode.alignedC (d : Measured.Kind) (a b c x y i j : Nat) :
    UniversalCode (fun M z => Aligned M d (z a) (z b) (z c) (z x) (z y) (z i) (z j)) := by
  unfold Aligned
  repeat' first | apply UniversalCode.readyC | apply UniversalCode.guardC |
    apply UniversalCode.some | apply UniversalCode.both

theorem Aligned.self (ready : ReadyAt V κ Φ N car p r i) :
    Aligned V κ Φ N car p p i i :=
  ⟨r,ready,ready,InternalTree.refl _ _,fun _ _ _ _ _ _ _ _ => .inl rfl⟩

theorem Aligned.trans
    (a : Aligned V κ Φ N car p q α.val β.val)
    (b : Aligned V κ Φ N car q s β.val γ.val) (le : α ≤ β) :
    Aligned V κ Φ N car p s α.val γ.val := by
  obtain ⟨r,pr,qr,g⟩ := a
  obtain ⟨t,qt,st,h⟩ := b
  obtain rfl := (ready_iff.mp qr).root (ready_iff.mp qt)
  exact ⟨r,pr,st,guarded_trans h g (ProductSpace.N.sub.mp le)⟩

theorem aligned_bound (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (mf : V.Map f V.omega A)
    (steps : ∀ a b : Iℕ V, a ≤ b → Aligned V κ Φ N car
      (V.app f a.val) (V.app f b.val) a.val b.val) :
    ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧
      ∀ i : Iℕ V, Guarded V q (V.app f i.val) i.val := by
  obtain ⟨r,r₀,_,_⟩ := steps 0 0 le_rfl
  apply prepared_limit std sc (car:=car) (r:=r)
  refine ⟨⟨_,mf⟩,?_⟩
  intro i
  obtain ⟨s,s₀,u,_⟩ := steps 0 i (ProductSpace.N.nonneg i)
  obtain rfl := (ready_iff.mp r₀).root (ready_iff.mp s₀)
  refine ⟨ready_iff.mp u,?_⟩
  intro j mj
  let a : Iℕ V := ⟨j,V.omega_ord.1 _ i.num _ mj⟩
  exact (steps a i (ProductSpace.N.lt.mpr mj).le).choose_spec.2.2

end
end IU11121.Spectra.FreshRows
