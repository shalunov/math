import IU11121RowsMeasuredHit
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

structure BaseChange (V W : ZFCModel.{0}) (ι : V.obj → W.obj) : Prop where
  inject : Function.Injective ι
  members : ∀ A z, W.mem z (ι A) ↔ ∃ a, V.mem a A ∧ ι a = z
  omega : ι V.omega = W.omega
  ordered : ∀ x y, ι (V.ordered x y) = W.ordered (ι x) (ι y)

theorem ground_change (M₀ : Presentation O) (g₀ : Generic O G₀) :
    BaseChange V (extension M₀ g₀) (check M₀ g₀) :=
  ⟨check_injective M₀ g₀,old_members M₀ g₀,rfl,old_ordered M₀ g₀⟩

theorem BaseChange.mem (h : BaseChange V W ι) (x y) : W.mem (ι x) (ι y) ↔ V.mem x y := by
  rw [h.members]
  exact ⟨fun ⟨_,m,e⟩ => h.inject e ▸ m,fun m => ⟨_,m,rfl⟩⟩

theorem BaseChange.edge (h : BaseChange V W ι) (f x y) : W.atPair (ι f) (ι x) (ι y) ↔ V.atPair f x y := by
  unfold IU16410.Sets.atPair
  rw [← h.ordered,h.mem]

theorem BaseChange.nat (h : BaseChange V W ι) (x) : W.mem (ι x) W.omega ↔ V.mem x V.omega := by
  rw [← h.omega,h.mem]

theorem BaseChange.naturals (h : BaseChange V W ι) {a : W.obj} (m : W.mem a W.omega) :
    ∃ i, V.mem i V.omega ∧ ι i = a :=
  (h.members V.omega _).mp (h.omega.symm ▸ m)

theorem BaseChange.sub (h : BaseChange V W ι) (x y) : W.sub (ι x) (ι y) ↔ V.sub x y := by
  refine ⟨fun s _ m => (h.mem _ _).mp (s _ ((h.mem _ _).mpr m)),?_⟩
  intro s z mz
  obtain ⟨i,mi,rfl⟩ := (h.members _ _).mp mz
  exact (h.mem _ _).mpr (s _ mi)

theorem BaseChange.empty (h : BaseChange V W ι) : ι V.empty = W.empty := by
  apply empty_bound (V:=W)
  intro x mx
  obtain ⟨i,mi,_⟩ := (h.members _ _).mp mx
  exact (V.laws.empty_spec _ mi).elim

theorem BaseChange.adjoin (h : BaseChange V W ι) (x y) :
    ι (V.adjoin x y) = W.adjoin (ι x) (ι y) := by
  apply W.laws.ext
  intro z
  rw [h.members,W.adjoin_iff,h.members]
  constructor
  · rintro ⟨i,mi,rfl⟩
    rcases (V.adjoin_iff _ _ _).mp mi with l|rfl
    · exact .inl ⟨_,l,rfl⟩
    exact .inr rfl
  rintro (⟨i,mi,rfl⟩|rfl)
  · exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inl mi),rfl⟩
  exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inr rfl),rfl⟩

theorem BaseChange.succ (h : BaseChange V W ι) (x) :
    ι (V.succ x) = W.succ (ι x) := by
  apply W.laws.ext
  intro z
  rw [h.members,W.mem_succ,h.members]
  constructor
  · rintro ⟨i,mi,rfl⟩
    rcases (V.mem_succ _ _).mp mi with l|rfl
    · exact .inl ⟨_,l,rfl⟩
    exact .inr rfl
  rintro (⟨i,mi,rfl⟩|rfl)
  · exact ⟨_,(V.mem_succ _ _).mpr (.inl mi),rfl⟩
  exact ⟨_,(V.mem_succ _ _).mpr (.inr rfl),rfl⟩

theorem BaseChange.two (h : BaseChange V W ι) : ι V.two = W.two := by
  change ι (V.succ (V.succ V.empty)) = W.succ (W.succ W.empty)
  rw [h.succ,h.succ,h.empty]

end
end IU11121.Spectra.FreshRows
