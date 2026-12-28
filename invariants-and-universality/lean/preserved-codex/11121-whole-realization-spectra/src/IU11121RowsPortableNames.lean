import IU11121RowsIterate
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

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}
variable {ψ : Formula}

variable {st : V.obj → Forcing.Stage V.toSets}

theorem parts_in_hull (tr : V.isTrans H) (m : V.mem (V.ordered x y) H) :
    V.mem x H ∧ V.mem y H := by
  have u := tr _ m _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨tr _ u _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    tr _ u _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem record_support (tr : V.isTrans H) (m : V.mem f H)
    (row : V.atPair f i (stageRecord V h B c e a b)) :
    V.mem h H ∧ V.mem B H ∧ V.mem c H ∧ V.mem a H := by
  have k := parts_in_hull tr (table_value_in_hull tr m row)
  have left := parts_in_hull tr k.1
  have right := parts_in_hull tr k.2
  exact ⟨left.1,left.2,(parts_in_hull tr right.1).1,(parts_in_hull tr right.2).1⟩

def CompactName (V : ZFCModel.{0}) (C a n : V.obj) :=
  ∀ z, V.mem z n → ∃ v p, z = V.ordered v p ∧ V.mem p C ∧
    ∃ u t q, V.atPair a u t ∧ V.atPair u v q

theorem compactD (V : ZFCModel.{0}) (C a n : ℕ) :
    V.D (fun z => CompactName V (z C) (z a) (z n)) := by
  unfold CompactName
  sets16410

theorem compact_name (P : Presentation O) (a x : V.obj) :
    ∃ n, CompactName V P.carrier a n ∧ ∀ G (g : Generic O G),
      g.mem (g.name x) (g.name a) → g.name n = g.name x := by
  obtain ⟨H,tr,ma⟩ := ground_transitive_cover V a
  obtain ⟨D,hD⟩ := V.cut H (V.env a) (fun z =>
    ∃ u t q, V.atPair (z 1) u t ∧ V.atPair u (z 0) q) (by sets16410)
  obtain ⟨T,prod⟩ := V.cartesian D P.carrier
  obtain ⟨n,mn,ev⟩ := name_slice P D x prod
  refine ⟨n,?_,?_⟩
  · intro z mz
    obtain ⟨v,p,mv,mp,rfl⟩ := (prod _).mp ((V.laws.power_spec _ _).mp mn _ mz)
    exact ⟨v,p,rfl,mp,((hD _).mp mv).2⟩
  intro G g m
  apply extensional P g
  intro z
  refine (ev G g z).trans (and_iff_left_of_imp ?_)
  intro mz
  obtain ⟨u,t,_,tu,eu⟩ := (g.members _ _).mp m
  rw [← eu] at mz
  obtain ⟨v,q,_,qv,ev'⟩ := (g.members _ _).mp mz
  have mu := (parts_in_hull tr (tr _ ma _ tu)).1
  have mv := (parts_in_hull tr (tr _ mu _ qv)).1
  exact ⟨v,(hD _).mpr ⟨mv,u,t,q,tu,qv⟩,ev'⟩

theorem CompactName.fits (name : CompactName V c a n) (room : NameRoom V f H B)
    (row : V.atPair f i (stageRecord V h X c e a b)) : V.mem n B := by
  obtain ⟨tr,m,T,prod,pow⟩ := room
  obtain ⟨_,_,mc,ma⟩ := record_support tr m row
  apply (pow n).mpr
  intro z mz
  obtain ⟨v,p,rfl,mp,u,t,q,tu,qv⟩ := name z mz
  have mu := (parts_in_hull tr (tr _ ma _ tu)).1
  have mv := (parts_in_hull tr (tr _ mu _ qv)).1
  exact (product_entry prod _ _).mpr ⟨mv,tr _ mc _ mp⟩

theorem CompactName.later (name : CompactName V c a n) (hist : MeasureHistory V φ ψ Z J f)
    (row : V.atPair f i (stageRecord V h X c e a b)) (mj : V.mem j J) (ij : V.mem i j)
    (later : V.atPair f j (stageRecord V H B c₁ e₁ a₁ b₁)) : V.mem n B := by
  obtain ⟨r,pr⟩ := prefix_exists V f j
  exact name.fits (hist.read mj pr later).1 ((prefix_at pr).mpr ⟨row,ij⟩)

end
end IU11121.Spectra.FreshRows
