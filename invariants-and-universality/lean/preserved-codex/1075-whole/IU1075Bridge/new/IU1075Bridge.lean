import IUJoin1075
import IU1075Lane
import IU1075Chain

/-! Apply the row chain to the genuine normal SL subgroup and transport
the graph back under the product law on Ω r × Ω r. -/
namespace IU1075.Source
noncomputable section
open InvariantsUniversality.JPCube (Cantor)
open IU1077 IU1075.Rows IU1075.Lane MeasureTheory Measure Function
open IUPostPopa (D₀ Above)
open scoped Classical
variable (r : Cantor)

def encode (x : Ω r) : Tape (Λ r) := fun p => digits (x p.1) p.2
def readRows (z : Tape (Λ r)) : Ω r := fun g => emb.invFun (fun n => z (g,n))

theorem read_meas : Measurable (readRows r) :=
  measurable_pi_iff.mpr fun g => emb.measurable_invFun.comp
    (measurable_pi_iff.mpr fun n => measurable_pi_apply (g,n))

theorem read_encode (x : Ω r) : readRows r (encode r x) = x :=
  funext fun g => emb.leftInverse_invFun (x g)

theorem encode_mp : MeasurePreserving (encode r) (law r) (fair (Λ r × ℕ)) := by
  have rows : MeasurePreserving (fun x : Ω r => fun g => digits (x g))
      (law r) (infinitePi (fun _ : Λ r => fair ℕ)) := by
    refine ⟨measurable_pi_iff.mpr fun g => meas.comp (measurable_pi_apply g),?_⟩
    unfold law
    rw [infinitePi_map_pi (f := fun _ => digits) _ (fun _ => meas)]
    simp only [digits_mp.map_eq]
  have flatten : MeasurePreserving (MeasurableEquiv.curry (Λ r) ℕ Bool).symm
      (infinitePi (fun _ : Λ r => fair ℕ)) (fair (Λ r × ℕ)) :=
    ⟨MeasurableEquiv.measurable _,infinitePi_map_curry_symm (fun _ _ => coin)⟩
  exact flatten.comp rows

theorem pair_mp : MeasurePreserving (Prod.map (encode r) (encode r))
    ((law r).prod (law r)) (pairs (Λ r × ℕ)) := (encode_mp r).prod (encode_mp r)

variable {Q : Type} [Group Q] [Countable Q]

theorem intertwines_of_kazhdan (hk : Kazhdan SL) (F : Subgroup Q)
    (c : Λ r → Ω r → D₀ F) (mc : ∀ g, Measurable[inferInstance, ⊤] (c g))
    (cc : ∀ g h x, c (g*h) x = c g (h • x) * c h x) :
    Intertwines r F c := by
  let : MeasurableSpace (D₀ F) := ⊤
  let : MeasurableSingletonClass (D₀ F) := ⟨fun _ => trivial⟩
  have : Countable (D₀ F) :=
    (QuotientGroup.mk'_surjective (F.subgroupOf (IUPostPopa.N F))).countable
  let i := (normalSL r).subtype.comp (slEquiv r).toMonoidHom
  have hi : Injective i := Subtype.val_injective.comp (slEquiv r).injective
  let C : Restricted i (D₀ F) := {
    c := fun d z => c (i d) (readRows r z)
    mc := fun d => (mc (i d)).comp (read_meas r)
    law := fun d e z => by rw [map_mul]; exact cc _ _ _
  }
  obtain ⟨J,mJ,hJ⟩ := chain C hi hk
  refine ⟨J ∘ Prod.map (encode r) (encode r),mJ.comp (pair_mp r).measurable,?_⟩
  intro k
  obtain ⟨d,rfl⟩ := (slEquiv r).surjective k
  filter_upwards [(pair_mp r).quasiMeasurePreserving.ae (hJ d)] with p hp
  change J (both (i d) (encode r p.1,encode r p.2)) =
    c (i d) (readRows r (encode r p.1)) * J (encode r p.1,encode r p.2) *
      (c (i d) (readRows r (encode r p.2)))⁻¹ at hp
  rw [read_encode,read_encode] at hp
  exact hp

end
end IU1075.Source
