import IU11122CheckedRayTable

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b S c g Q K H R A B L U e t n x y q p i l r z u δ f : V.obj}

variable {ord : Forcing.Order V.toSets} (P : Presentation ord) {G : Set V.obj}
    (gen : Generic ord G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- Both sides are subsets of the checked full pool. Testing against
its old codes therefore identifies the entire row, including all
representatives of a rational. -/
theorem old_ray_row {X' b' K' H' R' t' B' S' c' z' δ' U' f' : (𝓔).obj}
    (table : CheckedRayTable P gen X b Q g K H R A B X' b' K' H' R' t' B')
    (decode : RayTableDecoder 𝓔 X' b' S' c' (ι Q) B' z' δ' U' f')
    (mx : V.mem x X) (mx' : (𝓔).mem (ι x) X') (cut : SignedCut V (V.app g x)) :
    (𝓔).app U' (ι x) = ι (V.app g x) := by
  have left : (𝓔).sub ((𝓔).app U' (ι x)) (ι Q) :=
    ((𝓔).laws.power_spec _ _).mp (decode.raw.1.2 _ mx').1
  have checked := signedCut_check P gen cut
  have right : (𝓔).sub (ι (V.app g x)) (ι Q) :=
    fun q mq => (table.pool _).mpr (checked.2.2.1 q mq).1
  apply (𝓔).laws.ext
  intro u
  by_cases mu : (𝓔).mem u (ι Q)
  · obtain ⟨q,mq,rfl⟩ := (old_members P gen Q u).mp mu
    exact (decode.member _ mx' _).trans ((and_iff_right mu).trans
      ((table.old q mq x mx).trans (old_iff P gen q (V.app g x)).symm))
  exact iff_of_false (fun h => mu (left u h)) (fun h => mu (right u h))

/-- The guard is total on the extension carrier. Its success is proved
on the checked old points, without any claim on other points. -/
structure GuardedRayExtension (X b S Q g K H R A B z : V.obj)
    (X' b' S' c' K' H' R' t' B' δ' U' g' : (𝓔).obj) : Prop where
  groundZero : V.mem z S ∧ ZeroCut V z
  table : CheckedRayTable P gen X b Q g K H R A B X' b' K' H' R' t' B'
  decoder : RayTableDecoder 𝓔 X' b' S' c' (ι Q) B' (ι z) δ' U' g'
  oldSource : ∀ x, V.mem x X → (𝓔).mem (ι x) X'
  oldRow : ∀ x, V.mem x X → (𝓔).app U' (ι x) = ι (V.app g x)
  passes : ∀ x, V.mem x X → SignedCut 𝓔 ((𝓔).app U' (ι x))
  oldValue : ∀ x, V.mem x X → (𝓔).app g' (ι x) = ι (V.app g x)

theorem guarded_ray_extension {X' b' S' c' : (𝓔).obj}
    (hx : ∀ x, V.mem x X ↔ SignedCut V x) (rb : Rays V X b)
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (sq : ∀ q, V.mem q Q ↔ SignedQ V q)
    (gr : GroundRayRecipes V X b S c Q g K H e R A t B)
    (hx' : ∀ y, (𝓔).mem y X' ↔ SignedCut 𝓔 y) (rb' : Rays 𝓔 X' b')
    (hs' : ∀ y, (𝓔).mem y S' ↔ SignedCut 𝓔 y) (rc' : Rays 𝓔 S' c') :
    ∃ z K' H' R' t' B' δ' U' g',
      GuardedRayExtension P gen X b S Q g K H R A B z X' b' S' c' K' H' R' t' B' δ' U' g' := by
  obtain ⟨K',H',R',t',B',table⟩ := checked_ray_table P gen hx rb hx' rb' sq gr
  obtain ⟨z,mz,zero⟩ := projection_zero hs
  have mz' := (hs' _).mpr (signedCut_check P gen ((hs _).mp mz))
  obtain ⟨δ',U',g',decode⟩ :=
    ray_table_decoder rb'.1 hs' rc' table.pool table.events mz' (checked_zero_cut P gen zero)
  have source (x) (mx : V.mem x X) := (hx' _).mpr (signedCut_check P gen ((hx _).mp mx))
  have cut (x) (mx : V.mem x X) := (hs _).mp (gr.measurable.1.2 x mx).1
  have row (x) (mx : V.mem x X) := old_ray_row P gen table decode mx (source x mx) (cut x mx)
  have ok (x) (mx : V.mem x X) : SignedCut 𝓔 ((𝓔).app U' (ι x)) := by
    rw [row x mx]
    exact signedCut_check P gen (cut x mx)
  exact ⟨z,K',H',R',t',B',δ',U',g',⟨mz,zero⟩,table,decode,source,row,ok,
    fun x mx => (decode.valid _ (source x mx) (ok x mx)).trans (row x mx)⟩

/-- Specialize to the same presentation and generic for a given fair product. -/
theorem fair_guarded_ray_extension {k j w a μ : V.obj} (fair : FairProduct V.toSets k j w a μ)
    (P₀ : Presentation (randomOrder V.laws fair.2.2.2.1))
    (gen₀ : Generic (randomOrder V.laws fair.2.2.2.1) G)
    {X' b' S' c' : (extension P₀ gen₀).obj}
    (hx : ∀ x, V.mem x X ↔ SignedCut V x) (rb : Rays V X b)
    (hs : ∀ y, V.mem y S ↔ SignedCut V y) (sq : ∀ q, V.mem q Q ↔ SignedQ V q)
    (gr : GroundRayRecipes V X b S c Q g K H e R A t B)
    (hx' : ∀ y, (extension P₀ gen₀).mem y X' ↔ SignedCut (extension P₀ gen₀) y)
    (rb' : Rays (extension P₀ gen₀) X' b')
    (hs' : ∀ y, (extension P₀ gen₀).mem y S' ↔ SignedCut (extension P₀ gen₀) y)
    (rc' : Rays (extension P₀ gen₀) S' c') :
    ∃ z K' H' R' t' B' δ' U' g',
      GuardedRayExtension P₀ gen₀ X b S Q g K H R A B z X' b' S' c' K' H' R' t' B' δ' U' g' :=
  guarded_ray_extension P₀ gen₀ hx rb hs sq gr hx' rb' hs' rc'

end
end IU11122
